import Refine.MoulinSealedBound.Moves.Witness
import Refine.MoulinSealedBound.Moves.Proof.TransferStep
import Refine.MoulinSealedBound.Keys.Proof.MakingShare
import Refine.MoulinSealedBound.Keys.Proof.Committee
import MoulinMajority.Sealed.OnBytes.Moves.Witness.Main
/-! # The code starts a resharing, and refuses a key that stands twice -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Laid Formed part keyHashAt ShareIs)
variable {G : Setup}
set_option exponentiation.threshold 2100
namespace Start
variable (T : Site) (X : Tables) (seeds : Party G → Dig) (i : Party G) (hedge : Dig)
abbrev machine : Machine G := ⟨T, X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, i, 0, hedge⟩
abbrev wallet : Wallet G := ⟨⟨seeds i, (machine T X seeds i hedge).pk, []⟩, []⟩
variable {M : Machine G}
theorem cx_at {ρ} (h : (G.members ρ).Nonempty) : M.cx ρ = List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ]) := by
  obtain ⟨j, hj⟩ := min_of_nonempty h
  have e : G.committee j = ρ := (mem_filter.1 (mem_of_min hj)).2
  have := Hop.eval_each (α := Dig) M.octet fun j : Party G => fn (G := G) (Sealed.OnBytes.hashIn "cohort" [M.T.bytes M.pk (G.committee j)])
  rw [Machine.cx, Site.cohorts, Hop.eval_map]
  erw [this]
  rw [hj, ← e]; rfl
theorem cx_length (ρ) (h : (G.members ρ).Nonempty) : (M.cx ρ).length = 64 := by rw [cx_at h]; exact List.length_ofFn
theorem cohort_at (hS : Suits M.T G M.X.K) (b κ) {ρ} (h : (G.members ρ).Nonempty) :
    M.runs b (wish (.old κ (.hash (cohort ρ)))) = (M.X.hashOf "cohort" [M.T.bytes M.pk ρ], b) := by
  have l : (M.T.bytes M.pk ρ).length < 2 ^ 64 := by
    rw [Site.bytes, List.length_append, List.length_append, length_flat _ M.pk 1568 fun j _ => hS.sized.key _, length_sort, hS.context]
    have := hS.laid.card_le ρ
    simp only [List.length_map, List.length_cons, List.length_nil]; omega
  have e : M.T.input M.pk (.hash (cohort (G := G) ρ).raw) = some (Sealed.OnBytes.hashIn "cohort" [M.T.bytes M.pk ρ]) := by
    show (if _ then _ else if _ then _ else _) = _
    simp only [List.headD_cons, List.length_replicate]
    rw [if_neg fun u => ?_, if_pos ⟨trivial, trivial, h, by simp, by simpa using l⟩]
    have := congrArg (fun y : Bytes => y.getD 0 0) (Option.some.inj u.2)
    cases ρ <;> simp [List.replicate_succ] at this <;> revert this <;> decide
  have u : M.runs b (wish (.old κ (.hash (cohort ρ)))) = (M.spot (.hash (cohort (G := G) ρ).raw), b) := by
    show (fun r : (Dig × RealKem.Purse G) × Tops => (r.1.1, (⟨r.1.2, r.2⟩ : Wallet G))) (Hop.eval M.octet
      (((·, b.tops) <$> M.T.value M.pk (.hash (cohort (G := G) ρ).raw)) >>= fun r => pure ((r.1, b.toPurse), r.2))) = _
    rw [Hop.eval_bind, Hop.eval_map]; rfl
  rw [u, Machine.spot, Site.value, e]
  · exact Prod.ext (Fixed.nth_self _) rfl
  all_goals nofun
theorem admitted (hS : Suits M.T G M.X.K) (b κ) {S key ρ named keyed cx} (ok : (MoulinMajority.Task.reshare (G := G) S key ρ).Ok)
    (h : ∀ ρ, cx ρ = List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ])) :
    M.runs b (admits (.reshare S key ρ) κ (written cx named keyed (.reshare (G := G) S key ρ))) = (true, b) := by
  rw [admits, M.step_bind, cohort_at hS b κ (ok.2.1.mono ok.1), M.step_bind, cohort_at hS _ κ (ρ := target (.reshare (G := G) S key ρ)) ok.2.2.2.2.2]
  refine Prod.ext (decide_eq_true ⟨h _, ?_⟩) rfl
  exact (if_pos rfl).mpr ⟨rfl, h _⟩
theorem sent_length (l : List (Party G)) (f : Party G → Acts G Ct) (b) : (M.runs b (l.mapM f)).1.length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Machine.step_bind, List.length_cons]; exact congrArg (· + 1) (ih _)
/-- Where the game starts the resharing t, the code does. -/
theorem opened (mv : MovingPart) (hS : Suits M.T G M.X.K) {b} (kp : M.Keeps b) {d d' task period u joins S key ρ s named keyed cx y}
    (mi : ∀ At Mv, M.Mirrors b At Mv d d') (sh : Short (G := G) (.inr (.open 0 task period u joins))) (k : Machine.kindOf task joins = 3) (free : d'.procs 0 = none)
    (ok : (MoulinMajority.Task.reshare (G := G) S key ρ).Ok) (mem : M.i ∈ everyone (.reshare S key ρ)) (h : ∀ ρ, cx ρ = List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ]))
    (od : M.order d' (.open 0 task period u joins) = .start 0 (.reshare S key ρ) s (written cx named keyed (.reshare (G := G) S key ρ)))
    (hl : named.length = 64) (hold : d'.holds M.i (wire G) (.reshare S key ρ) (written cx named keyed (.reshare (G := G) S key ρ)) = some y) :
    ∃ z w x st n, step M.T M.X M.pk M.i (M.seeds M.i) M.hedge d (.inr (.open 0 task period u joins)) = some (z, w) ∧ z.word = .nonce n ∧
      z.trusts = (if M.i ∈ S then none else some (named, key)) ∧ z.cts.length = (placed (.reshare S key ρ) (mates M.i (.reshare S key ρ))).length ∧
      w.procs 0 = some (.moving x (.reshare S key ρ) st none 0) := by
  obtain ⟨Mv, -, hv⟩ := mv G M hS
  obtain ⟨w, e₁, e₂, e₃⟩ := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 b d d' 0 task period u joins sh k kp (mi _ _)
  have rd : (wire G).shape (written cx named keyed (.reshare (G := G) S key ρ)) (MoulinMajority.Task.reshare (G := G) S key ρ).committee (target (.reshare (G := G) S key ρ)) =
      some (bare (.reshare S key ρ), named) := Making.reads G (.reshare S key ρ) cx named keyed hS.laid.ok ok hl
  rw [od, Desk.step] at e₂ e₃
  simp only [hold] at e₂ e₃
  rw [if_pos ⟨free, ok, mem⟩, M.step_bind, admitted hS b _ ok h] at e₂ e₃
  simp only [not_true_eq_false, if_false, Machine.step_bind] at e₂ e₃
  have at0 := e₃.procs 0
  generalize hs : w.2.procs 0 = q at at0
  have e₄ (b) (x : Said G × Desk G) : M.runs b (pure x) = (x, b) := rfl
  simp only [e₄, update_self] at at0 e₂
  cases at0 with
  | some v =>
    rename_i z
    rcases z with ⟨x, st, rid, age⟩ | ⟨x, t, st, rid, age⟩ | ⟨z, _⟩
    · exact v.2.2.2.elim
    · obtain ⟨rfl, rfl, rfl, -⟩ := v
      refine ⟨w.1, w.2, x, st, _, e₁, congrArg (·.word) e₂, ?_, by rw [e₂]; exact sent_length .., hs⟩
      rw [e₂]; dsimp only
      erw [rd]; rfl
    · rcases v with ⟨a, -, -, -, c⟩ | ⟨_, _, _, _, c, -⟩
      · revert a c; cases z.stands <;> simp
      · cases c
theorem order_eq (d' : Desk G) (x) {o} (h : fixed M.octet (Making.order M.pk (fun ρ => List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ])) M.i (d'.named.map fun y => (y.1, y.2.1)) x) = .pure o) :
    M.order d' x = o := by
  have e : Making.order M.pk M.cx M.i (d'.named.map fun y => (y.1, y.2.1)) x =
      Making.order M.pk (fun ρ => List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ])) M.i (d'.named.map fun y => (y.1, y.2.1)) x := by
    have c (j : Party G) : M.cx (G.committee j) = _ := cx_at ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    cases x <;> simp only [Making.order, c]
  rw [Hop.fixed_eval _ (quiet_order ..).1] at h
  rw [Machine.order, e]
  exact (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem keyed (key : KeyInfo) : fixed M.octet (Making.keyHash key) = .pure (keyHashAt M.X key) := rfl
theorem short {S key ρ named} (hG : G.Ok) (ok : (MoulinMajority.Task.reshare (G := G) S key ρ).Ok) (hl : named.length = 64) (cx : ℕ → Dig) :
    let parts := written (fun ρ => List.ofFn (cx ρ)) named (keyHashAt M.X key) (.reshare (G := G) S key ρ)
    (encode parts).length < 2 ^ 60 ∧ decodeParts (encode parts) = some parts := by
  intro parts
  have c : #S ≤ 128 := (card_le_card ok.1).trans (Sealed.OnBytes.few_members hG _)
  have wide : ((S.sort (· ≤ ·)).flatMap fun j => [Fin.ofNat 256 (G.point j), 0]).length = 2 * #S := by rw [List.length_flatMap]; simp [mul_comm]
  have each : ∀ y ∈ parts, y.length ≤ 300 := fun y m => by
    simp only [parts, written, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (rw [keyHashAt, List.length_ofFn]; norm_num) | (rw [List.length_ofFn]; norm_num) | (rw [List.length_cons, wide]; omega) | omega | decide +kernel
  have all (l : List Bytes) (h : ∀ y ∈ l, y.length ≤ 300) : (encode l).length ≤ l.length * 700 := by
    induction l with
    | nil => simp [encode_form]
    | cons p l ih =>
      have a := ih fun q m => h q (.tail _ m); have b := h p (.head _)
      have c : Byte.lenBytes p.length ≤ p.length + 1 := by have := Nat.log2_le_self (8 * p.length); unfold Byte.lenBytes; omega
      rw [Byte.encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, Byte.le_length]; omega
  have l : (encode parts).length ≤ 9 * 700 := all parts each
  exact ⟨by omega, Byte.decode_encode _ (l.trans_lt (by norm_num))⟩
/-- The bytes of a committee whose keys differ have the form that the crate reads. -/
theorem formed (hS : Suits M.T G M.X.K) (inj : Injective M.pk) : Formed (G.threshold M.home) #(G.members M.home) (M.T.bytes M.pk M.home) := by
  let N : Keys.Machine G := ⟨⟨M.home, M.T.context M.home⟩, M.X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, M.seeds, M.i, 0, 0⟩
  have h : Keys.Suits N.T G N.X.K := ⟨hS.laid, hS.context _, hS.sized, hS.valid, hS.wide⟩
  exact Keys.Machine.formed_of (M := N) h fun a ha c hc e => inj ((Keys.Machine.key_member h ha).symm.trans (Eq.trans e (Keys.Machine.key_member h hc)))
end Start
open Start in
theorem starts_of (mv : MovingPart) : Starts := fun G T X seeds hedge S key ρ named i period u hS ok inj apart hl => by
  let M := machine T X seeds i hedge; let b := wallet T X seeds i hedge
  obtain ⟨sl, dc⟩ := short (M := M) hS.laid.ok ok hl fun ρ => X.hashOf "cohort" [T.bytes M.pk ρ]
  have op (l) := Making.opens G M.pk (fun ρ => List.ofFn (X.hashOf "cohort" [T.bytes M.pk ρ])) M.octet S key ρ named (keyHashAt X key) i l 0 period u hS.laid.ok ok inj
    (fun _ => List.length_ofFn) apart hl (keyed key)
  have rd : (wire G).shape (written (fun ρ => List.ofFn (X.hashOf "cohort" [T.bytes M.pk ρ])) named (keyHashAt X key) (.reshare (G := G) S key ρ))
      (MoulinMajority.Task.reshare (G := G) S key ρ).committee (target (.reshare (G := G) S key ρ)) = some (bare (.reshare S key ρ), named) := Making.reads G (.reshare S key ρ) (fun ρ => List.ofFn (X.hashOf "cohort" [T.bytes M.pk ρ])) named (keyHashAt X key) hS.laid.ok ok hl
  have out {j} (hj : j ∈ G.members ρ) : j ∉ S := fun m => ok.2.2.2.1 ((mem_filter.1 hj).2.symm.trans (mem_filter.1 (ok.1 m)).2)
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨z, w, x, st, n, e, a₁, a₂, -, a₄⟩ := opened (M := M) mv hS (b := b) ⟨rfl, rfl⟩ (d := {}) (d' := {}) (y := (0, ⟨fun _ => none, G.members ρ⟩))
      (fun _ _ => ⟨rfl, .nil, fun _ => .none⟩) ⟨sl, fun _ => by rw [Refine.Moulin.part, dc]; exact hl⟩ (if_pos (.inl rfl)) rfl ok (mem_union_right _ hi) (fun _ => rfl)
      (order_eq _ _ ((op []).2 hi)) hl (by
        unfold Desk.holds; erw [rd]
        exact (if_pos rfl).trans (if_neg (out hi)))
    exact ⟨z, w, x, st, n, e, a₁, a₂.trans (if_neg (out hi)), a₄⟩
  · have home : key.committee = M.home := (mem_filter.1 (ok.1 hi)).2.symm
    let κ : Ring G := ⟨fun _ => none, ∅⟩
    have good : (M.under b κ named [(i, key, 0)]).Good :=
      ⟨⟨hS.laid, formed hS inj, fun _ => hl, hS.wide⟩, hS.sized, fun y m => by rw [List.mem_singleton.1 m]; exact home,
        fun y m _ => by rw [List.mem_singleton.1 m]; exact ⟨by funext k; simp [cut]; rfl, mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩
    obtain ⟨x, hx⟩ := share_exists _ good (List.mem_singleton_self _)
    have held : M.Holds b (key, x) (named, key, 0, κ) := ⟨rfl, hx.shared.1.symm, Keys.points_of hx, fun _ _ m => (by cases m), good, fun _ _ => rfl, hx⟩
    obtain ⟨z, w, s, st, n, e, a₁, -, a₃, a₄⟩ := opened (M := M) mv hS (b := b) ⟨rfl, rfl⟩ (d := { shares := [(key, x)] }) (d' := { named := [(named, key, 0, κ)] })
      (y := (0, ⟨fun _ => none, G.members ρ⟩)) (fun _ _ => ⟨rfl, .cons held .nil, fun _ => .none⟩) ⟨sl, fun c => (by cases c)⟩ (if_pos (.inr (by rw [Refine.Moulin.part, dc]; rfl))) rfl ok
      (mem_union_left _ hi) (fun _ => rfl) (order_eq _ _ ((op _).1 hi (by simp))) hl (by
        unfold Desk.holds; erw [rd]
        refine (if_pos rfl).trans ((if_pos hi).trans ?_)
        simp; exact ⟨rfl, rfl⟩)
    refine ⟨x, z, w, s, st, n, e, a₁, a₃.trans ?_, a₄⟩
    have m : mates i (.reshare (G := G) S key ρ) = G.members ρ := if_neg fun c => out c hi
    rw [show M.i = i from rfl, m, Sealed.OnBytes.Moves.placed, List.length_append, length_sort, length_sort, show (MoulinMajority.Task.reshare (G := G) S key ρ).receivers = G.members ρ from rfl]
    simp
open Start in
theorem refuses_of (mv : MovingPart) : Refuses := fun G T X seeds hedge key i task period u hS sh twice => by
  let M := machine T X seeds i hedge
  obtain ⟨Mv, -, hv⟩ := mv G M hS
  obtain ⟨w, e₁, e₂, e₃⟩ := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 (wallet T X seeds i hedge) {} {} 0 task period u (some key) sh (if_pos (.inl rfl)) ⟨rfl, rfl⟩
    ⟨rfl, .nil, fun _ => .none⟩
  have od : M.order {} (.open 0 task period u (some key)) = .copy 0 0 := by
    rw [Machine.order, Making.order]
    unfold startOn
    refine (congrArg _ (if_neg fun ⟨a, c, _⟩ => twice ?_)).trans rfl
    rw [c rfl] at a
    exact a
  rw [od] at e₂ e₃
  refine ⟨w.2, e₁.trans (congrArg some (Prod.ext e₂ rfl)), ?_⟩
  have := e₃.procs 0
  generalize w.2.procs 0 = q at this
  have z : (M.runs (wallet T X seeds i hedge) (Desk.step M.i (wire G) {} (.inr (.copy 0 0)))).1.2.procs 0 = none := by
    simp only [Desk.step, update_eq_self, ite_self]; rfl
  rw [z] at this; cases this; rfl
end Refine.MoulinSealedBound.Moves
