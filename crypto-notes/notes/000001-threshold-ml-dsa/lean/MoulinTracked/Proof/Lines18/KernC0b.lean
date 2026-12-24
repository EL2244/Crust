import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000

theorem c0b : (chk tb cn1 t0 sA0 21 19 527547949168463872 && chk tb cn1 t0 sB0 21 19 524057686106870848 &&
    (chk tb cn1 t0 sA0 40 1 101235792111430000 && chk tb cn1 t0 sB0 40 1 101577286585003536)) = true := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
