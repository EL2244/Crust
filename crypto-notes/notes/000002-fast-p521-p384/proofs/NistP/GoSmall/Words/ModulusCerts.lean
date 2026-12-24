import NistP.GoSmall.Words.ModulusCode
import NistP.GoSmall.Words.ModulusSpecs
import NistP.Cert.Inv.ArithCert
namespace NistP.GoSmall.Words.Modulus

arith_cert enter_ok : enter on code.enter
arith_cert leave_ok : leave on code.leave
arith_cert sum_ok : sum on code.add
arith_cert diff_ok : diff on code.sub
arith_cert exact_p384 : upd p384 on code.exactX_p384m
arith_cert mod_p384 : upd p384 on code.modX_p384m
arith_cert zero_p384 : updZero p384 on code.modX_p384m
arith_cert exact_n384 : upd n384 on code.exactX_n384m
arith_cert mod_n384 : upd n384 on code.modX_n384m
arith_cert zero_n384 : updZero n384 on code.modX_n384m
arith_cert exact_p521 : upd p521 on code.exactX_p521m
arith_cert mod_p521 : upd p521 on code.modX_p521m
arith_cert zero_p521 : updZero p521 on code.modX_p521m
arith_cert exact_n521 : upd n521 on code.exactX_n521m
arith_cert mod_n521 : upd n521 on code.modX_n521m
arith_cert zero_n521 : updZero n521 on code.modX_n521m

end NistP.GoSmall.Words.Modulus
