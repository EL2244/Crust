import NistP.Small.X86.InvertCode
import NistP.Cert.Inv.ArithCert
namespace NistP.Small.X86.Invert

arith_cert exact384 : exactSpec 13 on inv384.exact
arith_cert exact521 : exactSpec 17 on inv521.exact
arith_cert leave_ok : leaveSpec on inv521.leave
arith_cert enter_p384 : enterSpec 13 params384.p on inv521.enter
arith_cert mod_p384 : modSpec 13 params384.p 0 tight loose on inv384.modP
arith_cert dom_p384 : modSpec 13 params384.p 0 loose tight on inv384.modP
arith_cert zero_p384 : zeroSpec 13 on inv384.modP
arith_cert end_p384 : modSpec 13 params384.p (2 ^ 29) tight loose on inv384.endP
arith_cert endZero_p384 : zeroSpec 13 on inv384.endP
arith_cert enter_n384 : enterSpec 13 params384.n on inv521.enter
arith_cert mod_n384 : modSpec 13 params384.n 0 tight loose on inv384.modN
arith_cert dom_n384 : modSpec 13 params384.n 0 loose tight on inv384.modN
arith_cert zero_n384 : zeroSpec 13 on inv384.modN
arith_cert end_n384 : modSpec 13 params384.n (2 ^ 29) tight loose on inv384.endN
arith_cert endZero_n384 : zeroSpec 13 on inv384.endN
arith_cert enter_p521 : enterSpec 17 params521.p on inv521.enter
arith_cert mod_p521 : modSpec 17 params521.p 0 tight loose on inv521.modP
arith_cert dom_p521 : modSpec 17 params521.p 0 loose tight on inv521.modP
arith_cert zero_p521 : zeroSpec 17 on inv521.modP
arith_cert end_p521 : modSpec 17 params521.p (2 ^ 29) tight loose on inv521.endP
arith_cert endZero_p521 : zeroSpec 17 on inv521.endP
arith_cert enter_n521 : enterSpec 17 params521.n on inv521.enter
arith_cert mod_n521 : modSpec 17 params521.n 0 tight loose on inv521.modN
arith_cert dom_n521 : modSpec 17 params521.n 0 loose tight on inv521.modN
arith_cert zero_n521 : zeroSpec 17 on inv521.modN
arith_cert end_n521 : modSpec 17 params521.n (2 ^ 29) tight loose on inv521.endN
arith_cert endZero_n521 : zeroSpec 17 on inv521.endN

end NistP.Small.X86.Invert
