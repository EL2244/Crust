import LedgerRules.QuietAdversaries
import LedgerRules.ShuffleCoins
import LedgerRules.ByteAdversaries
/-! Byte adversaries: the clash terms vanish; for those that write nothing only 2MN/|W| is left. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.Exp
open LedgerRules.Criterion Classical Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} {X : Exp W A} {w' : A → Ev × Nat} {L : Leak} {n M N : Nat}
variable (X) in
/-- the adversary works on bytes, the design shows typed records, runs touch at most N terms (M no constants) -/
structure Byte (e : Code W G a) (n M N : Nat) : Prop where
  adv : ∃ B : BAdv W A, X.s = e.strat B ∧ ∀ o g ws, B o = .inl (g, ws) → e.Tg g ws.length
  hon : X.Hon e
  sm : {x | X.Sm x}.Finite
  size : X.Size e.c n M N
variable (X w' L) in
/-- Adv ≤ d / |Ω| + 2MN / |W| for every test on bytes seen and leak, in every large universe of terms -/
def Adv (e : Code W G a) (n M N : Nat) (d : Finset Term → Nat) : Prop := ∃ U0 : Finset Term, ∀ U, U0 ⊆ U →
  ∀ E : List A × Doc W → Doc Nat → Prop, (∀ o a b, LeakEq a b → E o a → E o b) →
    #{o : Om W G a U | ∃ t p, X.run (labR U e.c e.tg o) n t p ∧ E (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} * Fintype.card W ≤
    (#{o : Om W G a U | ∃ t p, (X.other w').grun (labR U e.c e.tg o) n t p ∧ E (t.obs (labR U e.c e.tg o)) (L X.roles p.x)} + d U) * Fintype.card W +
      2 * (M * N * Fintype.card (Om W G a U))
variable {e : Code W G a}
theorem no_clash (ok : X.Ok) (pre : X.Pre) (b : X.Byte e n M N) (U) : #{o : Om W G a U | X.Clash a e.tg n (labI U e.c o)} = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ ⟨t, p, r, nc, s⟩ => by
    obtain ⟨B, h1, h2⟩ := b.adv; obtain ⟨_, _, r', k⟩ := valid_byte ok pre b.hon h1 h2 (coded_I U e.c o) r
    exact s ((run_uniq ok.wire r.1 r'.1).1 ▸ k nc))
variable (ok : X.Ok) (cnt : CountBox X.D X.mde X.P L X.accts X.roles) (b : X.Byte e n M N) (b' : (X.other w').Byte e n M N)
include ok cnt b b'
theorem bytes (pre : X.Pre) (pre' : (X.other w').Pre) : X.Adv w' L e n M N fun U => #{o : Om W G a U | X.Off L w' n (labI U e.c o)} := by
  obtain ⟨U0, f⟩ := fit_ex ok pre b.sm b.size; obtain ⟨U1, f'⟩ := fit_ex (ok.other w') pre' b'.sm b'.size
  refine ⟨U0 ∪ U1, fun U s E hE => ?_⟩
  have := sound (a := a) (tg := e.tg) ok cnt (f U (union_subset_left s)) (f' U (union_subset_right s)) E hE
  rwa [no_clash ok pre b, no_clash (ok.other w') pre' b'] at this
theorem bytes_quiet (rd : ∀ d x, ¬ X.Rd d x) (fl : X.Flat) (q : X.Quiet L fun _ => w') :
    X.Adv w' L e n M N fun _ => 0 := by
  have sy : ∀ r, X.Check L (fun _ => w') r ↔ (X.other w').Check L (fun _ => X.w) r := fun r =>
    ⟨fun ⟨p, q, x, y, z⟩ => ⟨q, p, y, x, Obs.Iso.symm z⟩, fun ⟨p, q, x, y, z⟩ => ⟨q, p, y, x, Obs.Iso.symm z⟩⟩
  have q' : (X.other w').Quiet L fun _ => X.w := ⟨(sy _).1 q.1, fun o h => by have := q.2 o ((sy _).2 h); simp only [sy] at this; exact this⟩
  have pre : ∀ {Y : Exp W A} {v}, Y.Ok → (∀ d x, ¬ Y.Rd d x) → Y.Flat → Y.Quiet L v → Y.Pre := fun ok rd fl q l k _ _ _ _ _ r =>
    let ⟨_, _, u, s, _⟩ := quiet_run ok rd fl q l k; ((run_uniq ok.wire r u).2.2 _ _).trans s.2.1
  have := bytes ok cnt b b' (pre ok rd fl q) (pre (ok.other w') rd ⟨fl.ex, fl.eq⟩ q')
  rwa [show (fun U => #{o : Om W G a U | X.Off L w' n (labI U e.c o)}) = fun _ => 0 from
    funext fun U => card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ h => let ⟨t, p, u, s, _⟩ := quiet_run ok rd fl q _ n; h ⟨t, p, ⟨u, s.2.1⟩, quiet_match ok cnt rd fl q _ n t p u⟩)] at this
#print axioms bytes
#print axioms bytes_quiet
end LedgerRules.Law.Exp
