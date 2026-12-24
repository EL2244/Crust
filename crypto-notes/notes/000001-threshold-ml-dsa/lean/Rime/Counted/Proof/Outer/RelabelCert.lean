import Cost.Proof.StepPick
import Rime.Counted.Proof.Outer.Relabel
import Rime.Counted.Proof.Plan
open Cost Rime.Model
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Shake (relabel carrier moveString called swap)
open Function (Injective)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {θ : Ghost x} {v w t : Val}

abbrev Seeds (x : Caps) := Fin x.ρ.n → Option Key
abbrev padded (xi : Seeds x) : Keys x.ρ x.W := fun j => (xi j).map Shake.Stock.pad
theorem first_eq (xi : Seeds x) : (relabel x.C x.S).first (padded xi) = (fun vk => (vk, xi, carrier vk (padded xi))) <$>
    each x.ρ.n fun j => (xi j).elim (pure none) fun y => some <$> (x.S.key y).via (onReal ⟨1, padded xi⟩) := by
  have e : (fun j => (padded xi j).map (Shake.seedOf x.C.w.vk)) = xi := funext fun j => by
    unfold padded; cases xi j; exacts [rfl, congrArg some (shows_wire x.suite _)]
  have g : (fun z => .ask (.inl (.inl z)) .ret) = onReal (x := x) ⟨1, padded xi⟩ := funext fun
    | .inl _ => rfl | .inr y => congrArg (fun y => (.ask (.inl (.inl (.inr y))) .ret : Over x (B x.L))) (move_none y).symm
  simp only [relabel, called, congrFun e, via_every, via_elim, via_fmap]
  rw [← g]; rfl
theorem first_made (x : Caps) : Made 1600 fun c => ∀ E δ φ κ [Fact (x.ρ ∈ Rime.rows)] [Scheme E x κ] (xi : Seeds x),
    _root_.Cost.Ex E δ (atop E (fullPort ⟨1, padded xi⟩ φ)) (_root_.Cost.Data.code xi) ((relabel x.C x.S).first (padded xi))
                  (fun y w => exact y.1 w.fst ∧ swapped ⟨y.2.2.getD 1, padded xi⟩ 0 y.2 w.snd) c
                  (5 * κ.key + 5 * (x.b * (x.lam + 83)) + 5 * (x.b * hashFee φ x.lam) + 1106000) := by
  refine ⟨.comp (.comp (.comp (.pair (.comp .snd .fst) (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))) (.pair .id (matches_made x).code))
    (.pair .fst (stored x .snd))) (.pair .id (keys_made x).code), fun E δ φ κ _ _ xi => ?_, Sized.out.trans (by decide +kernel)⟩
  rw [first_eq]
  refine Ex.mono (ex_map (n' := 1101000) ((keys_made x).spec E δ φ κ _ xi) fun vk u hu => ?_) (fun _ _ => id) (by omega)
  have a : Ev E (pair (_root_.Cost.Data.code xi) u) vk exact _ _ := ev_stored (ev_snd (r := table (sized _)) fun j => sized_maybe (hu j))
  have b : Ev E (pair (_root_.Cost.Data.code xi) u) xi exact .fst 1 := Ev.by rfl rfl
  refine Ev.le ((b.two a).comp (m' := 1100016) ?_) (by omega)
  rintro _ ⟨_, _, rfl, rfl, rfl⟩
  refine Ev.le (Ev.keep (m' := 13) ((matches_made x).spec E vk xi) fun _ g => ?_) (by omega)
  refine Ev.by rfl ⟨rfl, rfl, vk, ?_, fun τ h => carrier_spec h⟩
  rw [g.1]
  exact congrArg (pair _ <| pair _ ·) ((congrArg _root_.Cost.Data.code (propext (carrier_iff vk xi)).symm).trans (code_bool _).symm)

theorem want_made (x : Caps) : Made 200 fun c => ∀ E δ φ κ θ [Fact (x.ρ ∈ Rime.rows)] [Scheme E x κ] (y : Shake.Want x.ρ.n) s t,
    y.2.1.1.length + y.2.1.2.length ≤ 128 → swapped θ 0 s t → _root_.Cost.Ex E δ (atop E (fullPort θ φ)) (pair (_root_.Cost.Data.code (2, y)) t)
      ((relabel x.C x.S).host (.inr y) s) (_root_.Cost.both (sized (2 ^ 16)) (swapped θ 0)) c
      (κ.sign + x.b * (x.lam + 83) + x.b * hashFee φ x.lam + 2100) := by
  apply Exists.intro; refine ⟨fun E δ φ κ θ _ _ ⟨j, ⟨a, m⟩, rnd⟩ ⟨xi, o⟩ t hl hs => ?_, ?_⟩
  · have e : (relabel x.C x.S).host (.inr (j, (a, m), rnd)) (xi, o) = (·, xi, o) <$> (xi j).elim (pure (whole none)) fun k =>
        (x.S.sign k a m rnd).via (onReal θ) := by
      have : o.getD 1 = θ.τ := hs.1
      simp only [relabel, called, _root_.Cost.via_via, this]
      exact congrArg (fun g => _ <$> (xi j).elim _ fun k => (x.S.sign k a m rnd).via g) (funext swap_called)
    rw [e]
    have := Fact.mk hl
    have : Has _ (xi, o) t := ⟨hs⟩
    obtain ⟨-, vk, rfl, -⟩ := hs
    let v := pair (_root_.Cost.Data.code (2, j, (a, m), rnd)) (_root_.Cost.Data.code (xi, vk, o.isSome))
    have := Var.by (v := v) (c := .comp .fst .snd) (r := sized _) (a := xi) (fun _ => rfl) ⟨rfl, parties_size xi⟩
    have := Var.by (v := v) (c := .comp .fst (.comp .snd .fst)) (r := sized 4) (a := j) (fun _ => rfl) ⟨rfl, party_size j⟩
    have := Var.by (v := v) (c := .comp .fst (.comp .fst (.comp .snd (.comp .snd .fst)))) (r := sized _) (a := a) (fun _ => rfl) ⟨rfl, le_rfl⟩
    have := Var.by (v := v) (c := .comp .snd (.comp .fst (.comp .snd (.comp .snd .fst)))) (r := sized _) (a := m) (fun _ => rfl) ⟨rfl, le_rfl⟩
    have := Var.by (v := v) (c := .comp .snd (.comp .snd (.comp .snd .fst))) (r := sized _) (a := rnd) (fun _ => rfl) ⟨rfl, le_rfl⟩
    refine Ex.mono (ex_map inferInstance fun r u hr => ev_keep (ev_id hr) Has.out) (fun _ _ g => ⟨sized_le (by norm_num) g.1, g.2⟩) ?_
    simp only [size_small, Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)

def namedCode (x : Caps) : Code := .comp (.pair (.num 1) (.pair (.num 0) (.pair (.comp body' .fst) (.pair .snd (.num 0)))))
  (.pair .id (.comp (keyed_made x).code (.pair (.comp .fst (.comp .snd .snd)) (.comp .snd body'))))
def relabelReduction (x : Caps) : Reduction where
  first := (first_made x).code
  ans := .comp .ask .fst
  host := pick (.comp .fst .fst) [.id, .ite (.comp .fst (.comp .snd .fst)) (andKeep (.comp .ask .fst) .id)
    (.ite (.comp .snd (.comp .snd .snd)) (andKeep (.comp .ask (namedCode x)) .id) (.pair (.num 0) .snd)), (want_made x).code] 0
  last := .fst
theorem ex_then {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {c d e : Code} {m n k : ℕ}
    (h : run E c v = pure (num (k + 1), m)) (H : _root_.Cost.Ex E δ J v p r d n) : _root_.Cost.Ex E δ J v p r (.ite c d e) (m + n + 1) := ⟨by
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if num (k + 1) = num 0 then _ else _) _)
  rw [if_neg nofun]
  exact H.out.right _ fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem ex_else {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {c d e : Code} {m n : ℕ}
    (h : run E c v = pure (num 0, m)) (H : _root_.Cost.Ex E δ J v p r e n) : _root_.Cost.Ex E δ J v p r (.ite c d e) (m + n + 1) := ⟨by
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
  rw [if_pos rfl]
  exact H.out.right _ fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem pass_on {y : Move x.ρ x.W} {s} (k : ℕ) (e : (_root_.Cost.Data.code y).fst = num (k + 1)) (hy : moveCall θ φ y (_root_.Cost.Data.code y)) (hb : (_root_.Cost.Data.code y).size ≤ φ.β)
    (hs : swapped θ 0 s t) : _root_.Cost.Ex E δ (atop E (fullPort θ φ)) (pair (pair (num 1) (_root_.Cost.Data.code y)) t)
      ((·, s) <$> (.ask (.inl (.inr y)) .ret : Over x y.Reply)) (_root_.Cost.both (moveReply y) (swapped θ 0)) (relabelReduction x).host (φ.β + φ.req + 120) := by
  refine Ex.mono (Ex.pick (k := 1) (m := 3) rfl rfl (ex_then (k := k) (m := 5) (by rw [← e]; rfl) (ex_map (n' := 1 + 6)
    (ex_down (U := fullPort θ φ) (z := .inr y) (a := ()) (s := φ.β + 3) (n := 1) (r := fun _ w => w = pair (num 1) (_root_.Cost.Data.code y)) (Ev.by rfl rfl) ?_)
    fun r u hr => ev_keep (n := 1) (ev_id hr) hs))) (fun _ _ => id) (by simp only [fullPort, port, size_small]; omega)
  rintro _ rfl
  exact ⟨⟨_, rfl, ⟨rfl, hy⟩, iff_of_false nofun nofun⟩, size_tag le_rfl hb⟩
theorem name_on [Fact (x.ρ ∈ Rime.rows)] {p : Description x.G} {s} (hb : (_root_.Cost.Data.code (.name p : Move x.ρ x.W)).size ≤ φ.β) (hs : swapped θ 0 s t) :
    _root_.Cost.Ex E δ (atop E (fullPort θ φ)) (pair (pair (num 1) (pair (num 0) (_root_.Cost.Data.code p))) t) ((relabel x.C x.S).host (.inl (.inr (.name p))) s)
                  (_root_.Cost.both (moveReply (.name p)) (swapped θ 0)) (relabelReduction x).host (φ.β + φ.req + 630200) := by
  refine Ex.mono (Ex.pick (k := 1) (m := 3) rfl rfl (ex_else (m := 5) rfl (n := φ.β + φ.req + 630160) ?_)) (fun _ _ => id)
    (by simp only [size_small]; omega)
  obtain ⟨xi, o⟩ := s
  have ⟨hτ, vk, e, hv⟩ := hs
  cases o with
  | none => exact Ex.mono (ex_else (m := 5) (n := 3) (by rw [e]; rfl) (Ex.pure (h := Ev.by (w := pair (num 0) t) rfl
      ⟨⟨⟨rfl, show 1 ≤ _ by norm_num⟩, trivial⟩, hs⟩))) (fun _ _ => id) (by omega)
  | some τ =>
    obtain rfl : τ = θ.τ := hτ
    have real_turn : real θ (Shake.turn θ.τ p) = p := congrArg (Description.mk p.name) (funext fun j => θ.τ.symm_apply_apply _)
    have test := (keyed_made x).spec E vk p.keys
    have a : Ev E (pair (pair (num 1) (pair (num 0) (_root_.Cost.Data.code p))) t) (Keyed θ (Shake.turn θ.τ p)) (sized 2) (.comp (keyed_made x).code
        (.pair (.comp .fst (.comp .snd .snd)) (.comp .snd body'))) (630000 + 13 + 1) :=
      (evAfter test (by rw [e]; rfl)).test (keyed_iff (hv _ rfl) p).symm
    have a2 := Small.out (Keyed θ (Shake.turn θ.τ p))
    refine Ex.mono (ex_then (k := 0) (m := 5) (by rw [e]; rfl) (ex_map (n' := 1 + 6) (ex_down (U := fullPort θ φ)
      (z := .inr (.name (Shake.turn θ.τ p))) (a := ()) (s := φ.β + 10) (n := 1 + (630000 + 13 + 1) + 1 + 16 + 1)
      (r := fun _ w => w = pair (num 1) (tuple [num 0, _root_.Cost.Data.code p, _root_.Cost.Data.code (Keyed θ (Shake.turn θ.τ p))]))
      (Ev.keep (m' := 16) a fun _ g => Ev.by rfl (by rw [g.1]; rfl)) ?_)
      fun r u hr => ev_keep (n := 1) (ev_id hr) hs)) (fun _ _ => id) (by simp only [fullPort, port]; omega)
    rintro _ rfl
    change (pair (num 0) (_root_.Cost.Data.code p)).size ≤ _ at hb
    exact ⟨⟨_, rfl, ⟨rfl, _, rfl, real_turn.symm ▸ ⟨rfl, (le_pair hb).2⟩⟩, iff_of_false nofun nofun⟩,
      by simp only [tuple, List.foldr, Val.size, size_small] at *; omega⟩
def relabelRates (x : Caps) : Rates :=
  { op := { a := 2150 + x.b * (x.lam + 83) }, req := { a := 630200, β := 1, req := 1 }, call := { a := 80, call := 1 }, bit₀ := 1, bit₁ := 1 }
theorem relabel_cert (x : Caps) : RelabelCert x 2400 (relabelRates x) { a := 1106000 + 5 * (x.b * (x.lam + 83)) }
    { sign := 1, calls := 1 } { key := 5, calls := 5 } := by
  refine ⟨relabelReduction x, ?_, fun E φ L δ _ N u hN κ _ => ⟨fun θ _ => swapped θ 0, fun θ => ⟨nofun, ?_, ?_, ?_⟩, fun _ _ _ _ h => h.1, ?_⟩⟩
  · have a := Sized.out (c := (relabelReduction x).host) (self := by unfold relabelReduction namedCode; infer_instance)
    have b := Sized.out (c := (first_made x).code)
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right b _) a) _).trans ?_
    simp only [relabelReduction, Code.size]; decide +kernel
  · rintro ((z | y) | y) v ⟨xi, o⟩ t k h ⟨_, e, hc, -⟩ hs <;> try cases h
    obtain rfl := Sum.inl.inj e
    obtain ⟨h0, h1, h2⟩ := hc
    obtain rfl : v = pair (num 0) (_root_.Cost.Data.code z) := by
      cases v with
      | num => cases z <;> cases h1
      | pair => exact congrArg₂ pair h0 h1
    have : o.getD 1 = θ.τ := hs.1
    simp only [relabel, this, swap_called]
    refine .ask (real_call (h1 ▸ h2)) fun r w hr => .ret ⟨by cases z <;> exact hr, rfl, ?_⟩
    change 1 + (pair (num 0) (_root_.Cost.Data.code z)).size + 1 + (0 + (hashFee φ (_root_.Cost.Data.code (moved θ z)).size + 64 + 6)) ≤ hashFee _ (_root_.Cost.Data.code z).size
    simp only [size_moved, hashFee, signing, Rates.at, relabelRates, Price.at, Val.size, size_small, Nat.add_mul, Nat.one_mul]
    omega
  · rintro ((z | y) | y) v s t k h ⟨_, e, hc, -⟩ hs
    · exact absurd rfl h
    all_goals obtain rfl := Sum.inl.inj e
    · obtain ⟨h0, h1, h2⟩ := hc
      obtain rfl : v = pair (num 1) (_root_.Cost.Data.code y) := by
        cases v with
        | num => cases h0
        | pair => exact congrArg₂ pair h0 h1
      replace h2 : (_root_.Cost.Data.code y).size ≤ φ.β := h2
      have key : _root_.Cost.Ex E δ (atop E (fullPort θ φ)) (pair (pair (num 1) (_root_.Cost.Data.code y)) t) ((relabel x.C x.S).host (.inl (.inr y)) s)
          (_root_.Cost.both (moveReply y) (swapped θ 0)) (relabelReduction x).host (φ.β + φ.req + 630200) := by
        cases y with
        | name p => exact name_on h2 hs
        | start => exact Ex.mono (pass_on 0 rfl (by exact ⟨rfl, h2⟩) h2 hs) (fun _ _ => id) (by omega)
        | deliver => exact Ex.mono (pass_on 1 rfl (by exact ⟨rfl, h2⟩) h2 hs) (fun _ _ => id) (by omega)
        | recover => exact Ex.mono (pass_on 2 rfl (by exact ⟨rfl, h2⟩) h2 hs) (fun _ _ => id) (by omega)
        | ack => exact Ex.mono (pass_on 3 rfl (by exact ⟨rfl, h2⟩) h2 hs) (fun _ _ => id) (by omega)
        | request => exact Ex.mono (pass_on 4 rfl (by exact ⟨rfl, h2⟩) h2 hs) (fun _ _ => id) (by omega)
      refine key.out.mono fun a z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
      simp only [midPort, port, signing, Rates.at, relabelRates, Price.at]; omega
    · obtain ⟨rfl, hl⟩ := hc
      refine (Ex.pick (k := 2) (m := 3) rfl rfl ((want_made x).spec E δ φ κ θ y s t hl hs)).out.mono fun a z g ⟨h1, h2⟩ =>
        ⟨sized_le (by norm_num) h1.1, 0, h1.2, ?_⟩
      simp only [midPort, port, signing, Rates.at, relabelRates, Price.at, Uses.at, size_small] at *; omega
  · exact fun a w s t k ha _ => .ret ⟨ha, by simp only; omega⟩
  · rintro _ _ ⟨xi, rfl, rfl⟩
    refine ((first_made x).spec E δ φ κ xi).out.mono fun a z g ⟨h1, h2⟩ => ⟨h1.1, h1.2, ?_⟩
    simp only [Price.at, Uses.at]; omega
end Rime.Counted.Outer
