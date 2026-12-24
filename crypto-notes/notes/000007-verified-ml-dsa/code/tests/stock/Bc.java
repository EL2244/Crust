// Bouncy Castle behind the lines of ossl.c (keygen, pure, det, vpure).
import java.io.*;
import org.bouncycastle.crypto.CipherParameters;
import org.bouncycastle.crypto.params.*;
import org.bouncycastle.crypto.signers.MLDSASigner;
import org.bouncycastle.util.encoders.Hex;
import org.bouncycastle.util.test.FixedSecureRandom;
public class Bc {
  static String L = System.getenv("SET");
  static MLDSAParameters P = L.equals("44") ? MLDSAParameters.ml_dsa_44 : L.equals("65") ? MLDSAParameters.ml_dsa_65 : MLDSAParameters.ml_dsa_87;
  static byte[] hex(String s) { return s.equals("-") ? new byte[0] : Hex.decode(s); }
  public static void main(String[] a) throws Exception {
    BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
    for (String l; (l = r.readLine()) != null; ) {
      String[] f = l.trim().split(" "); String o;
      try {
        MLDSASigner s = new MLDSASigner();
        if (f[0].equals("vpure")) {
          s.init(false, new ParametersWithContext(new MLDSAPublicKeyParameters(P, hex(f[1])), hex(f[2])));
          byte[] m = hex(f[3]); s.update(m, 0, m.length); o = s.verifySignature(hex(f[4])) ? "1" : "0";
        } else {
          MLDSAPrivateKeyParameters k = new MLDSAPrivateKeyParameters(P, hex(f[1]));
          if (f[0].equals("keygen")) o = Hex.toHexString(k.getPublicKeyParameters().getEncoded()) + " " +
              Hex.toHexString(k.getParametersWithFormat(MLDSAPrivateKeyParameters.EXPANDED_KEY).getEncoded());
          else {
            CipherParameters p = f[0].equals("pure") ? new ParametersWithRandom(k, new FixedSecureRandom(hex(f[4]))) : k;
            s.init(true, new ParametersWithContext(p, hex(f[2])));
            byte[] m = hex(f[3]); s.update(m, 0, m.length); o = Hex.toHexString(s.generateSignature());
          }
        }
      } catch (RuntimeException e) { o = f[0].equals("vpure") ? "0" : "-"; }
      System.out.println(o); System.out.flush();
    }
  }
}
