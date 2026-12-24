import Refine.MoulinSealedBound.ChosenMoves.Witness
import Refine.MoulinSealedBound.ChosenMoves.Proof.TransferStep
import Refine.MoulinSealedBound.Keys.Proof.MakingShare
import Refine.MoulinSealedBound.ChosenMoves.Proof.Using
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Main
/-! # The code starts a resharing, and refuses a key that stands twice -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Laid Formed part keyHashAt ShareIs)
variable {G : Setup}
set_option exponentiation.threshold 2100
namespace Start
variable (X : Tables) (seeds : Party G → Dig) (i : Party G) (hedge : Dig)
abbrev machine : Machine G := ⟨X, fun x => x.law.support_nonempty.some, fun x => x.law.support_nonempty.some, seeds, i, 0, hedge⟩
abbrev wallet : Wallet G := ⟨⟨seeds i, (machine X seeds i hedge).pk, []⟩, []⟩
variable {M : Machine G}
/-- Ciphertexts to different parties leave the first bytes, and one secret for each ciphertext. -/
theorem sent_once (s) (d : Party G → Deal G) (l : List (Party G)) (n : l.Nodup) (b : Wallet G) (h : (b.made.map (·.1.1)).Nodup) (u : ∀ x ∈ b.made, x.1.1 ∉ l) :
    let z := (M.runs b (l.mapM fun j => wish (.send s (d j) j))).2; (z.made.map (·.1.1)).Nodup ∧ z.tops = b.tops := by
  induction l generalizing b with
  | nil => exact ⟨h, rfl⟩
  | cons a l ih =>
    obtain ⟨na, nl⟩ := List.nodup_cons.1 n
    simp only [List.mapM_cons, Machine.step_bind]
    rw [Machine.runs_wish, Machine.low_send]
    dsimp only
    split_ifs
    · exact ih nl b h fun x m c => u x m (.tail _ c)
    · refine ih nl _ ?_ fun x m c => (List.mem_append.1 m).elim (fun m => u x m (.tail _ c)) fun m => na (by rw [List.mem_singleton.1 m] at c; exact c)
      rw [List.map_append, List.nodup_append]
      exact ⟨h, List.nodup_singleton _, fun y m z v e => by
        obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
        exact u x mx (by rw [e, List.mem_singleton.1 v]; exact .head _)⟩
theorem sent_length (l : List (Party G)) (f : Party G → Acts G Ct) (b) : (M.runs b (l.mapM f)).1.length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Machine.step_bind, List.length_cons]; exact congrArg (· + 1) (ih _)
/-- Where the game starts the resharing t, the code does. -/
theorem opened (mv : MovingPart) (hS : M.Ok) {b} (kp : M.Keeps b) (b₁ : b.made = []) (b₂ : b.tops = []) {d d' task period u joins S key ρ s named keyed old o new y}
    (mi : ∀ At Mv, M.Mirrors b At Mv d d') (sh : Short (G := G) (.inr (.open 0 task period u joins o new))) (k : Machine.kindOf task joins = 3) (free : d'.procs 0 = none)
    (ok : (MoulinMajority.Task.reshare (G := G) S key ρ).Ok) (mem : M.i ∈ everyone (.reshare S key ρ)) (tk : Takes M.pk M.X.K M.i (.reshare S key ρ) (old, new)) (hl : named.length = 64) :
    let parts := written (fun r => M.cx (if r = ρ then new else old)) named keyed (.reshare (G := G) S key ρ)
    M.order (Machine.shelf d) (.open 0 task period u joins o new) = .start 0 (.reshare S key ρ) s parts (old, new) → d'.holds M.i M.W (.reshare S key ρ) parts = some y →
    ∃ z w x st n, step M.X M.pk M.i (M.seeds M.i) M.hedge d (.inr (.open 0 task period u joins o new)) = some (z, w) ∧ z.word = .nonce n ∧
      z.trusts = (if M.i ∈ S then none else some (named, key)) ∧ z.cts.length = (placed (.reshare S key ρ) (mates M.i (.reshare S key ρ))).length ∧
      w.procs 0 = some (.moving x (.reshare S key ρ) st none 0) := by
  intro parts od hold
  obtain ⟨Mv, -, hv⟩ := mv G M hS
  have go := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 b d d' 0 task period u joins o new sh k kp (mi _ _)
  have rd : M.W.shape parts (MoulinMajority.Task.reshare (G := G) S key ρ).committee (target (.reshare (G := G) S key ρ)) =
      some (bare (.reshare S key ρ), named) := Making.reads G (.reshare S key ρ) (fun r => M.cx (if r = ρ then new else old)) named keyed hS.laid.ok ok hl
  have ne : key.committee ≠ ρ := fun c => ok.2.2.2.1 c.symm
  have q (b : Wallet G) (x : Wish G) (n : noted x = false) : M.runs b (wish x) = (M.asks b x, b) := Prod.ext rfl (by rw [Machine.runs_wish]; exact M.low_keeps b x n)
  dsimp only at go
  rw [od, Desk.step] at go
  simp only [hold] at go
  rw [if_pos ⟨free, ok, mem⟩, M.step_bind, Machine.runs_admits b _ old new parts tk.1 tk.2.1,
    decide_eq_true ⟨by show (M.cx (if key.committee = ρ then new else old)).drop 2 = _; rw [if_neg ne], (if_pos rfl).mpr ⟨rfl, by show (M.cx (if ρ = ρ then new else old)).drop 2 = _; rw [if_pos rfl]⟩⟩] at go
  simp only [not_true_eq_false, if_false, Machine.step_bind, q _ (.old ..) rfl] at go
  obtain ⟨w, e₁, e₂, e₃, -⟩ := go (by
    have nd : (placed (.reshare (G := G) S key ρ) (mates M.i (.reshare S key ρ))).Nodup := by
      rw [Sealed.OnBytes.ChosenMoves.placed, List.nodup_append]
      exact ⟨sort_nodup .., sort_nodup .., fun a u c v e => (mem_sdiff.1 ((mem_sort _).1 u)).2 (e ▸ (mem_inter.1 ((mem_sort _).1 v)).2)⟩
    obtain ⟨a₁, a₂⟩ := sent_once (M := M) s (fun j => ⟨bare (.reshare S key ρ), parts, M.W.keyIn (listing (.reshare S key ρ) (old, new) j) j⟩) _ nd
      (M.learnt b old new key.committee ρ) (by rw [show (M.learnt b old new key.committee ρ).made = [] from b₁]; exact .nil) (by rw [show (M.learnt b old new key.committee ρ).made = [] from b₁]; nofun)
    refine ⟨fun x u y v e => congrArg (·.2) (List.inj_on_of_nodup_map a₁ u v (congrArg (·.1) e)), fun x u y v e => ?_⟩
    erw [a₂, Machine.learnt, b₂] at u v
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at u v
    rcases u with rfl | rfl <;> rcases v with rfl | rfl
    exacts [rfl, (ne (congrArg (·.old) e)).elim, (ne (congrArg (·.old) e).symm).elim, rfl])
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
      refine ⟨w.1, w.2, x, st, _, e₁, congrArg (·.word) e₂, ?_, by rw [e₂]; dsimp only; rw [List.length_map, List.length_zip, sent_length, min_self], hs⟩
      rw [e₂]; dsimp only
      erw [rd]; rfl
    · rcases v with ⟨a, -, -, -, c⟩ | ⟨_, _, _, _, _, c, -⟩
      · revert a c; cases z.stands <;> simp
      · cases c
theorem encoded_length (l : List Bytes) (h : ∀ y ∈ l, y.length ≤ 300) : (encode l).length ≤ l.length * 700 := by
  induction l with
  | nil => simp [encode_form]
  | cons p l ih =>
    have a := ih fun q m => h q (.tail _ m); have b := h p (.head _)
    have c : Byte.lenBytes p.length ≤ p.length + 1 := by have := Nat.log2_le_self (8 * p.length); unfold Byte.lenBytes; omega
    rw [Byte.encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, Byte.le_length]; omega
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
  have l : (encode parts).length ≤ 9 * 700 := encoded_length parts each
  exact ⟨by omega, Byte.decode_encode _ (l.trans_lt (by norm_num))⟩
end Start
open Start in
theorem starts_of (mv : MovingPart) : Starts := fun G X seeds hedge S key ρ named old new i period u hS hc ok tk apart differ hl => by
  let M := machine X seeds i hedge; let b := wallet X seeds i hedge
  have hM : M.Ok := ⟨hS, hc⟩
  have ne : key.committee ≠ ρ := fun c => ok.2.2.2.1 c.symm
  obtain ⟨sl, dc⟩ := short (M := M) hS.laid.ok ok hl fun r => X.hashOf "cohort" [if r = ρ then new else old]
  have cx : (fun r => (List.ofFn (if r = ρ then M.octet (.inr (.inl (Sealed.OnBytes.hashIn "cohort" [new]))) else M.octet (.inr (.inl (Sealed.OnBytes.hashIn "cohort" [old]))) : Dig) : Bytes)) =
      fun r => List.ofFn (X.hashOf "cohort" [if r = ρ then new else old]) := funext fun r => by
    by_cases h : r = ρ
    exacts [congrArg List.ofFn ((if_pos h).trans (by rw [if_pos h]; rfl)), congrArg List.ofFn ((if_neg h).trans (by rw [if_neg h]; rfl))]
  have op (l) := Making.opens G X.K M.pk M.octet S key ρ named (keyHashAt X key) old new i l 0 period u hS.laid.ok ok tk apart
    (fun e => differ (List.ofFn_injective (by have := ((congrFun cx _).symm.trans e).trans (congrFun cx _); rwa [if_neg ne, if_pos rfl] at this))) hl (M.eval_keyHash key)
  erw [cx] at op
  have rd : M.W.shape (written (fun r => M.cx (if r = ρ then new else old)) named (keyHashAt X key) (.reshare (G := G) S key ρ))
      (MoulinMajority.Task.reshare (G := G) S key ρ).committee (target (.reshare (G := G) S key ρ)) = some (bare (.reshare S key ρ), named) := Making.reads G (.reshare S key ρ) (fun r => M.cx (if r = ρ then new else old)) named (keyHashAt X key) hS.laid.ok ok hl
  have out {j} (hj : j ∈ G.members ρ) : j ∉ S := fun m => ok.2.2.2.1 ((mem_filter.1 hj).2.symm.trans (mem_filter.1 (ok.1 m)).2)
  have lo : M.Listed old key.committee := (Machine.listed_iff hS.laid).2 ⟨tk.1, fun a ha c hc e => tk.2.2.1 (mem_union_left _ ha) (mem_union_left _ hc) (by
    show Making.keyAt (if G.committee a = key.committee then old else new) a = Making.keyAt (if G.committee c = key.committee then old else new) c
    rwa [if_pos (mem_filter.1 ha).2, if_pos (mem_filter.1 hc).2])⟩
  have so := lo.brief hS.laid
  have sn : new.length < 2 ^ 60 := by have := hS.laid.card_le ρ; rw [show new.length = 99 + 1568 * #(G.members ρ) from tk.2.1.2.1]; omega
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨z, w, x, st, n, e, a₁, a₂, -, a₄⟩ := opened (M := M) mv hM (b := b) ⟨rfl, rfl⟩ rfl rfl (d := {}) (d' := {}) (y := (0, ⟨fun _ => none, G.members ρ⟩))
      (fun _ _ => ⟨rfl, .nil, fun _ => .none⟩) ⟨sl, fun _ => by rw [Refine.Moulin.part, dc]; exact hl, so, sn⟩ (if_pos (.inl rfl)) rfl ok (mem_union_right _ hi) tk hl
      ((op []).2 hi) (by
        unfold Desk.holds; erw [rd]
        exact (if_pos rfl).trans (if_neg (out hi)))
    exact ⟨z, w, x, st, n, e, a₁, a₂.trans (if_neg (out hi)), a₄⟩
  · have home : key.committee = M.home := (mem_filter.1 (ok.1 hi)).2.symm
    let κ : Ring G := ⟨fun _ => none, ∅⟩
    have lo' : M.Listed old M.home := home ▸ lo
    have good : (M.under b old κ named [(i, key, 0)]).Good :=
      ⟨⟨hS.laid, lo'.formed, fun _ => hl, hS.wide⟩, hS.sized, fun y m => by rw [List.mem_singleton.1 m]; exact home,
        fun y m _ => by rw [List.mem_singleton.1 m]; exact ⟨by funext k; simp [cut]; rfl, mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩
    obtain ⟨x, hx⟩ := share_exists _ good (List.mem_singleton_self _)
    have cm : bytes x.public.committee.bytes.val = old := hx.shared.2.1.1
    have held : M.Holds b (key, x) (named, key, 0, κ) := ⟨rfl, hx.shared.1.symm, Keys.points_of hx, fun _ _ m => (by cases m), cm ▸ lo', cm ▸ good, fun _ _ => rfl, cm ▸ hx⟩
    obtain ⟨z, w, s, st, n, e, a₁, -, a₃, a₄⟩ := opened (M := M) mv hM (b := b) ⟨rfl, rfl⟩ rfl rfl (d := { shares := [(key, x)] }) (d' := { named := [(named, key, 0, κ)] })
      (y := (0, ⟨fun _ => none, G.members ρ⟩)) (fun _ _ => ⟨rfl, .cons held .nil, fun _ => .none⟩) ⟨sl, fun c => (by cases c), by decide, sn⟩ (if_pos (.inr (by rw [Refine.Moulin.part, dc]; rfl))) rfl ok
      (mem_union_left _ hi) tk hl ((op _).1 hi (by simp [Machine.shelf, cm, show bytes x.public.name.val = named from hx.shared.1]) []) (by
        unfold Desk.holds; erw [rd]
        refine (if_pos rfl).trans ((if_pos hi).trans ?_)
        simp; exact ⟨rfl, rfl⟩)
    refine ⟨x, z, w, s, st, n, e, a₁, a₃.trans ?_, a₄⟩
    have m : mates i (.reshare (G := G) S key ρ) = G.members ρ := if_neg fun c => out c hi
    rw [show M.i = i from rfl, m, Sealed.OnBytes.ChosenMoves.placed, List.length_append, length_sort, length_sort, show (MoulinMajority.Task.reshare (G := G) S key ρ).receivers = G.members ρ from rfl]
    simp
open Start in
theorem refuses_of (mv : MovingPart) : Refuses := fun G X seeds hedge key i task period u old new hS hc sh bad => by
  let M := machine X seeds i hedge
  obtain ⟨Mv, -, hv⟩ := mv G M ⟨hS, hc⟩
  have go := (hv (fun _ _ _ _ => False) fun _ _ _ _ _ _ => id).1 (wallet X seeds i hedge) {} {} 0 task period u (some key) old new sh (if_pos (.inl rfl)) ⟨rfl, rfl⟩
    ⟨rfl, .nil, fun _ => .none⟩
  have od : M.order (Machine.shelf (G := G) {}) (.open 0 task period u (some key) old new) = .copy 0 0 := by
    rw [Machine.order, Making.order]
    by_cases k : ((((decodeParts task).getD []).getD 1 []).headD 0).val = 3
    swap
    · unfold startOn
      rw [Hop.eval_bind, Hop.eval_bind]
      exact congrArg _ (if_neg fun ⟨_, c, _⟩ => k (by rw [c rfl]; rfl))
    simp only [k, Option.isSome_some, or_true, if_true, Option.some_or, Option.elim_some, ne_eq, not_true_eq_false, if_false, show (3 : ℕ) ≠ 1 by decide]
    refine bad.elim (fun a => Making.needsKeys G X.K M.pk M.octet i 0 _ _ key true _ old new k (.inl a)) fun ⟨j, m, n⟩ => three_refused k fun S k' _ _ _ t => n ?_
    have mi : i ∈ G.members (G.committee i) := mem_filter.2 ⟨mem_univ _, rfl⟩
    have := t.2.2.2 j (by rw [mates]; erw [if_pos mi]; exact mem_erase.2 ⟨(mem_erase.1 m).1, mem_union_right _ (mem_erase.1 m).2⟩)
    rw [Sealed.OnBytes.ChosenMoves.listing] at this; erw [if_pos (mem_erase.1 m).2] at this; exact this
  dsimp only at go
  rw [od, M.runs_self] at go
  obtain ⟨w, e₁, e₂, e₃, -⟩ := go ⟨nofun, nofun⟩
  refine ⟨w.2, e₁.trans (congrArg some (Prod.ext e₂ rfl)), ?_⟩
  have := e₃.procs 0
  generalize w.2.procs 0 = q at this
  cases this; rfl
end Refine.MoulinSealedBound.ChosenMoves
