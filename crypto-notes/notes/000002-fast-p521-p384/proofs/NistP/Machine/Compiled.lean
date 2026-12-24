import Isa.Sym.Extract
/-! Certificates are evaluated by compiled code unless `Kernel/Cert` is imported. -/
macro_rules | `(tactic| cert_decide) => `(tactic| native_decide)
