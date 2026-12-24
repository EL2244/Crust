import MoulinMajority.Counted.Proof.Coordinator.GateFit
import MoulinMajority.Counted.Proof.Coordinator.GateLong
import MoulinMajority.Counted.Proof.Coordinator.GateOwn
open Cost MoulinMajority.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j m n n' n'' s β π : ℕ}
  {S S' : _root_.Cost.Rep (Approvals.Hosts G)} {r : _root_.Cost.Rep X}
variable (k : Kit G)

abbrev stores (τ : Trace G) : Prop := τ.joins = true ∧ τ.n = if τ.makes = true then 26 else 5
def before (τ : Trace G) (common : Bytes) : D G Bytes :=
  if τ.n = 0 then hashed "rid" (τ.parts ++ pieces (.replicate (common.length / 64) 64) common) else pure τ.digest
def after (x : Trace G × Bytes × Bytes) : Report :=
  if x.1.makes = true ∧ x.1.n = 24 then { x.1.r with rho := keyAt (x.1.party, x.2) }
  else if x.1.makes = true ∧ x.1.n = 26 then { x.1.r with t := vectorAt (x.1.party, x.2) } else x.1.r
def replying (τ : Trace G) (c : ℕ) (common private' : Bytes) : D G Bytes := do
  let d ← before τ common
  let dg ← hashed "view" [d, common]
  modify fun s => { s with traces := s.traces.set c { τ with r := after (τ, common, private'), n := τ.n + 1, digest := dg } }
  let y ← Approvals.pass (.reply c common private') id
  if stores τ ∧ 1 < y.length then do
    let _ ← (after (τ, common, private')).keyHash
    modify fun s => { s with disk := (τ.party, ⟨τ.new, dg, (after (τ, common, private')).rho, (after (τ, common, private')).t,
      (after (τ, common, private')).name⟩) :: s.disk }
    pure y
  else pure y
theorem respond_eq (c : ℕ) (common private' : Bytes) : respond k c common private' = MonadState.get >>= fun s => s.traces[c]?.elim failure fun τ =>
    Approvals.need τ.live >>= fun _ => if stores τ ∧ s.read k (k.host τ.party) τ.new ≠ none then
      set { s with traces := s.traces.set c { τ with live := false } } >>= fun _ => failure else replying τ c common private' := by
  unfold respond
  refine congrArg _ (funext fun s => ?_)
  cases s.traces[c]? with
  | none => rfl
  | some τ =>
    dsimp only [Option.elim]
    refine congrArg _ (funext fun _ => ?_)
    have e : after (τ, common, private') = if τ.makes = true ∧ τ.n = 24 then
        { τ.r with rho := rhoOf fun l => (τ.fitted common private' 0 l).1 } else if τ.makes = true ∧ τ.n = 26 then
        { τ.r with t := Moulin.Proof.reduced fun c => (τ.fitted common private' (c % (G.f (G.committee τ.party) + 1)) (c / (G.f (G.committee τ.party) + 1))).1 }
        else τ.r := by
      unfold after; split_ifs with p q
      · rw [fitted_eq, p.2]; rfl
      · rw [fitted_eq, q.2]; rfl
      · rfl
    unfold replying before
    rw [e]
    refine if_congr Iff.rfl rfl ?_
    by_cases p : τ.n = 0
    · rw [if_pos p, if_pos p]
    · rw [if_neg p, if_neg p]
theorem evApp {x y : Bytes} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' n) : Ev E v (x ++ y) (sized (a + b))
    (.comp (ap .add (ap .low .fst (_root_.Cost.span .fst)) (ap .shl .snd (_root_.Cost.span .fst))) (.pair c c'))
    (m + n + 1 + (6 * a + 2 * b + 4 * wd a + 28) + 1) := inferInstance
theorem more_made : Made 100 fun c => ∀ E (y : Bytes) w, back y w → Ev E w (1 < y.length) (sized 2) c (2 ^ 39) := by
  apply Exists.intro; refine ⟨fun E y w h => ?_, ?_⟩
  · have A : Ev E w y.length (sized (wd (2 ^ 38 - 3))) _ _ := have := ev_id (E := E) h; inferInstance
    have B : Ev E w (y.length - 1) (sized (wd (2 ^ 38 - 3))) _ _ := inferInstance
    exact (inferInstance : Ev E w (1 < y.length) (sized 2) _ _).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evStores {τ : Trace G} (h : Ev E v τ (trace β) c m) : Ev E v (stores τ) (sized 2) (.comp (.ite (.comp (placeCode 5) .id)
    (ap .eq (.comp (placeCode 6) .id) (.ite (.comp (placeCode 4) .id) (.num 26) (.num 5))) (.num 0)) c) (m + 400 + 1) :=
  Ev.comp (m' := 400) h fun w u => have : Has _ τ w := ⟨u⟩
    (evAnd (evIs (a := 2) got) (evSame (b₁ := 301) got (evIte (evIs (a := 2) got) (evNumber 26) (evNumber 5)))).le (by decide)
theorem evKeyAt {π} [Lends E G k β π] {x : Party G × Bytes × Bytes} (h : Ev E v x (_root_.Cost.both seat (_root_.Cost.both (sized β) (sized β))) c m) :
    Ev E v (keyAt x) (sized 300) (.comp (keyAt_made k).code c) (m + (2 ^ 43 + 2 ^ 30 + 20000 * β + 2 ^ 9 * π) + 1) :=
  h.comp ((keyAt_made k).spec E β π x)
theorem evVectorAt {π} [Lends E G k β π] {x : Party G × Bytes × Bytes} (h : Ev E v x (_root_.Cost.both seat (_root_.Cost.both (sized β) (sized β))) c m) :
    Ev E v (vectorAt x) (sized (2 ^ 16)) (.comp (vectorAt_made k).code c) (m + (2 ^ 43 + 2 ^ 30 + 20000 * β + 2 ^ 9 * π) + 1) :=
  h.comp ((vectorAt_made k).spec E β π x)
theorem evRenew {x : Report} {y : Shared.Gauss.Key} {T : Vec 6 Fq} (R : Ev E v x report c m) (h : Ev E v y (sized a) c' n)
    (h' : Ev E v T (sized b) c'' n') : Ev E v (⟨x.committee, x.name, y, T, x.origin⟩ : Report) report (.pair (.comp (placeCode 0) c)
      (.pair (.comp (placeCode 1) c) (.pair c' (.pair c'' (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c))))) (3 * m + n + n' + 20) :=
  have S : Slim x := let ⟨_, _, _, u, _⟩ := R.out; u.2
  (evReport (r := ⟨x.committee, x.name, y, T, x.origin⟩) S (evNew (codePair (h := rosterOf (flat R)) (h' := codePair (h := nameOf (flat R))
    (h' := codePair (h := h) (h' := codePair (h := h') (h' := oldOf (flat R)))))))).le (by omega)
theorem after_makes : Makes k (2 ^ 16 + 2 ^ 15) (fun β => _root_.Cost.both (trace (G := G) β) (_root_.Cost.both (sized β) (sized β))) after (fun _ _ => report)
    ⟨33 * 2 ^ 38, 20480, 0, 528, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    have R : Ev E w x.1.r report _ _ := got
    have K : Ev E w (x.1.party, x.2) (_root_.Cost.both seat (_root_.Cost.both (sized β) (sized β))) _ _ := evBoth got got
    have M : Ev E w (x.1.makes = true) (sized 2) _ _ := evIs (a := 2) got
    have N : Ev E w x.1.n cnt _ _ := got
    have A := evRenew R (evKeyAt k K) (vectorOf (flat R))
    have B := evRenew R (keyOf (flat R)) (evVectorAt k K)
    unfold after
    apply Ev.le
    · apply evIte (evAnd M (evSame N (evNumber 24))) A
      exact evIte (evAnd M (evSame N (evNumber 26))) B R
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem before_does : Does k (2 ^ 13) (fun β => _root_.Cost.both (trace (G := G) β) (sized β)) (fun x => before x.1 x.2) (fun _ _ => hash)
    ⟨33 * 2 ^ 19, 16896, 0, 0, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S _ x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    have A := evApp (E := E) (v := w) (evParts (evCons (evLabel "rid") (evNil (k := 0)))) (evApp (x := encode x.1.parts) (a := β) got
      (evChopped (d := x.2) (a := β) got (L.large.2.2.trans (by decide))))
    apply dLe
    · apply dIte (evSame gotCode (evNumber 0))
      · have e : encode (label "rid" :: (x.1.parts ++ pieces (.replicate (x.2.length / 64) 64) x.2)) =
            encode [label "rid"] ++ (encode x.1.parts ++ chopped x.2) := by
          simp only [chopped, encode_form, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil]
        rw [← e] at A
        intro _
        apply dHashed A
        exact bitsBig E (by decide +kernel)
      · exact fun _ => dPure got
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Gate
