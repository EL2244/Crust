// Checks composite.txt against the composite KEM of Bouncy Castle, as told below. From this folder, with Java 21:
//
//     java -cp bcprov-jdk18on-1.85.2.jar Bouncy.java composite.txt
//
// For each vector the library reads the private key, encodes the public key to the pinned bytes, and decapsulates the
// pinned ciphertext to the pinned secret. It then encapsulates on the vector's coins, and must give the pinned ciphertext
// and secret, which the crate's test decapsulates. Its generator of EC keys draws again on scalars of low weight, so
// the vectors at the edges of the draw skip this step. Exit 0: all agree.
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.KeyFactory;
import java.security.MessageDigest;
import java.security.Security;
import java.security.spec.PKCS8EncodedKeySpec;
import java.security.spec.X509EncodedKeySpec;
import java.util.Arrays;
import java.util.HexFormat;
import javax.crypto.KeyGenerator;
import org.bouncycastle.asn1.iana.IANAObjectIdentifiers;
import org.bouncycastle.asn1.pkcs.PrivateKeyInfo;
import org.bouncycastle.asn1.sec.ECPrivateKey;
import org.bouncycastle.asn1.sec.SECNamedCurves;
import org.bouncycastle.asn1.sec.SECObjectIdentifiers;
import org.bouncycastle.asn1.x509.AlgorithmIdentifier;
import org.bouncycastle.asn1.x509.SubjectPublicKeyInfo;
import org.bouncycastle.crypto.digests.SHAKEDigest;
import org.bouncycastle.jcajce.CompositePrivateKey;
import org.bouncycastle.jcajce.SecretKeyWithEncapsulation;
import org.bouncycastle.jcajce.interfaces.MLKEMPrivateKey;
import org.bouncycastle.jcajce.spec.KEMExtractSpec;
import org.bouncycastle.jcajce.spec.KEMGenerateSpec;
import org.bouncycastle.jce.provider.BouncyCastleProvider;
import org.bouncycastle.math.ec.WNafUtil;
import org.bouncycastle.util.BigIntegers;
import org.bouncycastle.util.test.FixedSecureRandom;

public class Bouncy {
    static final String NAME = "MLKEM1024-ECDH-P521-SHA3-256";
    static final BigInteger N = SECNamedCurves.getByName("secp521r1").getN();

    static byte[] shake(byte[] input, int length) {
        SHAKEDigest xof = new SHAKEDigest(256);
        xof.update(input, 0, input.length);
        byte[] out = new byte[length];
        xof.doFinal(out, 0, length);
        return out;
    }

    static BigInteger scalar(byte[] bytes, int from) {
        BigInteger v = new BigInteger(1, Arrays.copyOfRange(bytes, from, from + 66)).mod(BigInteger.TWO.pow(521));
        return v.mod(N.subtract(BigInteger.ONE)).add(BigInteger.ONE);
    }

    static byte[] point(BigInteger scalar) {
        return SECNamedCurves.getByName("secp521r1").getG().multiply(scalar).getEncoded(false);
    }

    static byte[] join(byte[] a, byte[] b) {
        return org.bouncycastle.util.Arrays.concatenate(a, b);
    }

    static SecretKeyWithEncapsulation encapsulate(String name, java.security.PublicKey key, byte[] coins) throws Exception {
        KeyGenerator kem = KeyGenerator.getInstance(name, "BC");
        kem.init(new KEMGenerateSpec.Builder(key, "", 256).withNoKdf().build(), new FixedSecureRandom(coins));
        return (SecretKeyWithEncapsulation) kem.generateKey();
    }

    static void same(String what, byte[] found, byte[] pinned) {
        if (!MessageDigest.isEqual(found, pinned)) throw new AssertionError(what + " differs");
    }

    public static void main(String[] args) throws Exception {
        Security.addProvider(new BouncyCastleProvider());
        var id = new AlgorithmIdentifier(IANAObjectIdentifiers.id_MLKEM1024_ECDH_P521_SHA3_256);
        var keys = KeyFactory.getInstance(NAME, "BC");
        var values = Files.readAllLines(Path.of(args[0])).stream().filter(line -> !line.startsWith("#"))
            .map(line -> HexFormat.of().parseHex(line.split(" = ")[1])).toList();
        int opened = 0, made = 0;
        for (int at = 0; at < values.size(); at += 5) {
            byte[] expanded = shake(values.get(at), 130), coins = values.get(at + 1), m = Arrays.copyOf(coins, 32);
            byte[] ec = new ECPrivateKey(521, scalar(expanded, 64), SECObjectIdentifiers.secp521r1).getEncoded();
            byte[] encoded = new PrivateKeyInfo(id, join(Arrays.copyOf(expanded, 64), ec)).getEncoded();
            var secret = (CompositePrivateKey) keys.generatePrivate(new PKCS8EncodedKeySpec(encoded));
            var inner = ((MLKEMPrivateKey) secret.getPrivateKeys().get(0)).getPublicKey();
            byte[] pk = join(inner.getPublicData(), point(scalar(expanded, 64)));
            var key = keys.generatePublic(new X509EncodedKeySpec(new SubjectPublicKeyInfo(id, pk).getEncoded()));
            byte[] again = SubjectPublicKeyInfo.getInstance(key.getEncoded()).getPublicKeyData().getOctets();
            same("pk", shake(again, 32), values.get(at + 2));

            BigInteger ephemeral = scalar(coins, 32);
            byte[] ct = join(encapsulate("ML-KEM", inner, m).getEncapsulation(), point(ephemeral));
            same("ct", shake(ct, 32), values.get(at + 3));
            KeyGenerator kem = KeyGenerator.getInstance(NAME, "BC");
            kem.init(new KEMExtractSpec.Builder(secret, ct, "", 256).withNoKdf().build());
            same("decapsulated ss", kem.generateKey().getEncoded(), values.get(at + 4));
            opened++;

            if (WNafUtil.getNafWeight(ephemeral) < 521 / 4) continue;
            var sent = encapsulate(NAME, key, join(m, BigIntegers.asUnsignedByteArray(66, ephemeral)));
            same("encapsulated ct", shake(sent.getEncapsulation(), 32), values.get(at + 3));
            same("encapsulated ss", sent.getEncoded(), values.get(at + 4));
            made++;
        }
        if (opened == 0 || made == 0) throw new AssertionError("no vector ran");
        System.out.println(id.getAlgorithm() + ": " + opened + " decapsulated, " + made + " encapsulated");
    }
}
