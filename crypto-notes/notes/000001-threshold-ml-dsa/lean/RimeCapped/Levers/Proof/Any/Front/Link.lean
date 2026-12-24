import RimeCapped.Levers.Proof.Any.Front.LinkRun
import RimeCapped.Levers.Proof.Any.Front.LinkOpen
import RimeCapped.Levers.Proof.Any.Front.LinkRefine
import RimeCapped.Levers.Proof.Any.Front.LinkReveal
import RimeCapped.Levers.Proof.Any.Front.LinkSign
import RimeCapped.Levers.Proof.Any.Front.LinkRespond
/-! # Any T of N: the middle game lies below the core behind the front -/
namespace RimeCapped.Levers.Any.Middle

theorem link (hk : Keeps) : Link := link_of hk fun _ hn hK h1 h2 hP _ a _ m _ _ T _ _ L s => match m with
  | .hash y => hash_sim a L T y | .ask z => ask_sim a L T z | .deal rest => deal_sim a L T rest | .name g => name_sim a L T g
  | .commit i => commit_sim a L T s i | .open h F S list sums => open_sim hn hK h1 h2 hP a L s T h F S list sums
  | .refine h sds es => refine_sim hn hK a L s T h sds es | .reveal h msg live => reveal_sim hn hK a L s T h msg live
  | .sign h sds tags => sign_sim hn hK a L s T h sds tags | .respond h j => respond_sim hn hK a L s T h j
  | .expire h => expire_sim a L T s h
end RimeCapped.Levers.Any.Middle
