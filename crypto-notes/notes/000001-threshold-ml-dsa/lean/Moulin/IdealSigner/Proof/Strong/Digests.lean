import Common.Hops.Proof.Logged
import Common.Hops.Proof.ToolsHold
import Moulin.IdealSigner.Proof.Strong.Wrap
import Moulin.IdealSigner.Proof.Released.Digests
/-! # Released entries are logged ones, and the strong game covers the one with late approval -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Late
open Common Classical Function
open Common.Hop (fixed_map avg_le_avg chance_on Seen calls_one spends_of leaves_true leaves_bind val val_le_rel lazy_le)
open Shared.Gauss.Four (ends_any last_le)
open Shared.Gauss.Core (leaves_weaken support_fixed)
open Released.Late (answer_grows answer_logged)
open Wrap (Won fixed_won)
open scoped ENNReal
variable (C : Caps)

abbrev Whole := Pair × State × Book
def begin : Prog Oracle Oracle.Answer (Unit × Whole) := (fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key
def host (x : Call) (σ : Whole) : Prog Oracle Oracle.Answer (x.Reply × Whole) :=
  (fun y => (y.1, σ.1, y.2, σ.2.2.note (entry y.2 x) x y.1)) <$> answer C σ.1 x σ.2.1
theorem entry_head {σ : State} {x e} (h : entry σ x = some e) : σ.log.head? = some (e.msg, e.mu) := by
  cases x <;> try cases h
  simp only [entry] at h
  split at h
  · cases h; assumption
  · cases h
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance

/-! ## The strong game covers the late one -/
def Below (B : Book) (B' : Released.Book) : Prop :=
  (∀ k, ∀ e ∈ B.opened k, B'.opened k = some (e.msg, e.mu)) ∧ ∀ e ∈ B.released, (e.msg, e.mu) ∈ B'.released
theorem Below.note {B B'} (h : Below B B') (σ : State) (x r) : Below (B.note (entry σ x) x r) (B'.note σ.log.head? x r) := by
  cases x <;> try exact h
  · cases r; · exact h
    refine ⟨fun k a e => ?_, h.2⟩
    simp only [Book.note, Released.Book.note, update_apply] at e ⊢
    split_ifs at e ⊢
    exacts [entry_head e, h.1 k a e]
  · rcases r with _ | _ | _ <;> try exact h
    refine ⟨h.1, fun e he => ?_⟩
    rcases List.mem_append.1 he with c | c
    exacts [List.mem_append_left _ (Option.mem_toList.2 (h.1 _ e (Option.mem_toList.1 c))), List.mem_append_right _ (h.2 e c)]
theorem val_map {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : β → σ → ℝ≥0∞) (f : α → β) (p : Prog Q R α) (s : σ) :
    val h fin (f <$> p) s = val h (fun a => fin (f a)) p s := by
  induction p generalizing s with
  | ret a => exact (Hop.val_ret ..).trans (Hop.val_ret h (fun a => fin (f a)) a s).symm
  | draw q k ih => exact (Hop.val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (Hop.val_draw ..).symm)
  | ask x k ih => exact (Hop.val_ask ..).trans ((congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (Hop.val_ask ..).symm)
theorem stronger : Stronger := fun C new A => by
  rw [game, Released.game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.OneKey.lazy_le_cover Oracle.law fun g => ?_)
  change fixed g _ true ≤ fixed g _ true
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  simp only [Proof.OneKey.fixed_play, fixed_map, Shared.Gauss.Core.avg_map, val_map]
  refine avg_le_avg fun s _ => val_le_rel (fun (a : Pair × State × Released.Book) (u : Whole) => a.1 = u.1 ∧ a.2.1 = u.2.1 ∧ Below u.2.2 a.2.2)
    ?_ ?_ _ _ _ ⟨rfl, rfl, nofun, nofun⟩
  · rintro o ⟨s, σ, B'⟩ ⟨_, _, B⟩ ⟨⟨⟩, ⟨⟩, i⟩
    rw [fixed_wins e, fixed_won e]
    refine pure_le fun ⟨k, hk, w⟩ => (pure_true (@decide_eq_true _ (_) ⟨k, hk, w.imp_left fun ⟨f, hf, ok, n⟩ => ⟨f, hf, ok, .inl ?_⟩⟩)).le
    cases new
    · exact fun x hx c => n (List.mem_map.2 ⟨_, i.2 x hx, c.1⟩)
    · exact fun x hx c => n (List.mem_map.2 ⟨_, i.2 x hx, c.1⟩)
  · rintro x ⟨s, σ, B'⟩ ⟨_, _, B⟩ F F' ⟨⟨⟩, ⟨⟩, i⟩ H
    rw [Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun y _ => H _ _ _ ⟨rfl, rfl, i.note ..⟩

/-! ## From messages to their digests -/
def Inside (B : Book) (l : List (Bytes × Bytes)) : Prop := (∀ k, ∀ a ∈ B.opened k, (a.msg, a.mu) ∈ l) ∧ ∀ a ∈ B.released, (a.msg, a.mu) ∈ l
theorem Inside.note {B l} {σ : State} (h : Inside B l) (s : l ⊆ σ.log) (x r) : Inside (B.note (entry σ x) x r) σ.log := by
  have same : Inside B σ.log := ⟨fun k a e => s (h.1 k a e), fun a e => s (h.2 a e)⟩
  cases x <;> try exact same
  · cases r; · exact same
    refine ⟨fun k a e => ?_, same.2⟩
    simp only [Book.note, update_apply] at e
    split_ifs at e
    exacts [List.mem_of_mem_head? (entry_head e), same.1 k a e]
  · rcases r with _ | _ | _ <;> try exact same
    exact ⟨same.1, fun a e => (List.mem_append.1 e).elim (fun c => same.1 _ a (Option.mem_toList.1 c)) (same.2 a)⟩
def clash (o : Output × Sig) (σ : Whole) : Prog Oracle Oracle.Answer Bool := match σ.2.1.key, o.1.forgery with
  | some (pk, _), some (m, _) => (fun mu => decide (∃ e ∈ σ.2.2.released, e.msg ≠ m ∧ e.mu = mu)) <$> digest (call <| Oracle.hash ·) pk m
  | _, _ => pure false
theorem message_le (A : Adversary) : (game C .message).chance A ≤
    (game C .mu).chance A + (Game.on Oracle.law begin (host C) clash).chance A := by
  refine last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o σ _ => ?_) A
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  rw [fixed_won e, fixed_won e]
  refine pure_le fun ⟨⟨pk, t⟩, hk, w⟩ => ?_
  rcases w with ⟨⟨m, s⟩, hf, ok, new | two⟩ | w
  · by_cases c : ∃ e ∈ σ.2.2.released, e.msg ≠ m ∧ e.mu = muAt (fun x => g (.hash x)) pk m
    · refine le_add_left (le_of_eq ?_)
      simp only [clash, show σ.2.1.key = some _ from hk, show o.1.forgery = some _ from hf, fixed_map, fixed_digest e, fixed_mu, PMF.pure_map]
      exact pure_true (@decide_eq_true _ (_) c)
    · have n : New .mu σ.2.2.released ⟨m, muAt (fun x => g (.hash x)) pk m, s.ct⟩ := fun x hx d =>
        c ⟨x, hx, fun z => new x hx ⟨z, d.2⟩, d.1⟩
      exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inl ⟨_, hf, ok, .inl n⟩⟩)).le
  · exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inl ⟨_, hf, ok, .inr two⟩⟩)).le
  · exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inr w⟩)).le
theorem clash_le (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (Game.on Oracle.law begin (host C) clash).chance A ≤ v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512) := by
  refine Common.Hop.Tools.collide_le Oracle.law _ _ A watched Common.Hop.tools Call.isOracle clash mark
    (fun σ L => Logged (σ.1, σ.2.1) L ∧ Inside σ.2.2 σ.2.1.log) (fun _ => ⟨nofun, nofun, nofun⟩)
    (fun x s L o h => ?_) (fun x σ L _ h => ?_) (fun o σ L h => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y a b _ => ?_) ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) 64 ⟨fun _ _ _ => trivial,
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_answer C _ x _)
        (by omega)))) (leaves_true _), fun o σ _ => Shared.Gauss.Share.calls_lower _ ?_⟩)
  · cases x <;> first | exact fun _ => h | cases o
  · rw [host, serve_map]
    exact leaves_bind (answer_logged C σ.1 x σ.2.1 L h.1) fun _ e => ⟨e.1, h.2.note e.2 ..⟩
  · unfold clash
    split
    swap; · exact nofun
    intro y y' e ap
    obtain ⟨a, ha, ne, eq⟩ := @of_decide_eq_true _ (_) e
    obtain ⟨tr, w, len, mem, e'⟩ := h.1 _ (h.2.2 a ha)
    have := ap ⟨.hash (tr ++ a.msg), w⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) ⟨.hash (take 64 y ++ _), y'⟩
      List.mem_cons_self (e'.symm.trans eq)
    exact ne (List.append_inj (Oracle.hash.inj this) (len.trans (length_take64 y).symm)).2
  · cases x <;> first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases o
  · cases z <;> first | exact Proof.Up.take_mass _ | cases a
  · unfold clash
    split
    exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Proof.Chain.calls_digest (fun _ => calls_one _) ..) (by omega)), trivial]
end Moulin.IdealSigner.Strong.Late
namespace Moulin.IdealSigner.Strong
theorem stronger : Stronger := Late.stronger
theorem digests : Digests := fun C A v M hv hM => (Late.message_le C A).trans (add_le_add le_rfl (Late.clash_le C A v M hv hM))
end Moulin.IdealSigner.Strong
