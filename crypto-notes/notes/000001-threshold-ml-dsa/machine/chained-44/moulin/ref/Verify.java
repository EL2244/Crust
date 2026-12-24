// Stock verifier: Bouncy Castle. Lines on stdin: PK CONTEXT MESSAGE SIGNATURE in hex ("-" for empty). Prints 1 or 0 for each line.
import java.io.*;
import org.bouncycastle.crypto.params.ParametersWithContext;
import org.bouncycastle.pqc.crypto.mldsa.*;
import org.bouncycastle.util.encoders.Hex;
public class Verify {
  static byte[] hex(String s) { return s.equals("-") ? new byte[0] : Hex.decode(s); }
  public static void main(String[] a) throws Exception {
    BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
    for (String l; (l = r.readLine()) != null; ) {
      String[] f = l.trim().split(" "); boolean ok;
      try {
        MLDSASigner s = new MLDSASigner();
        s.init(false, new ParametersWithContext(new MLDSAPublicKeyParameters(MLDSAParameters.ml_dsa_44, hex(f[0])), hex(f[1])));
        byte[] m = hex(f[2]); s.update(m, 0, m.length); ok = s.verifySignature(hex(f[3]));
      } catch (RuntimeException e) { ok = false; }
      System.out.println(ok ? 1 : 0); System.out.flush();
    }
  }
}
