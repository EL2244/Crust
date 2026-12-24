import Moulin.IdealSigner.Proof.Released.Base
/-! # Released messages are logged ones, and a new message has a new μ but for a collision -/
noncomputable section
namespace Moulin.IdealSigner.Released.Late
open Common Classical Function
open Common.Hop (fixed_map avg_le_avg on_le Seen calls_one spends_of leaves_true leaves_bind)
open Shared.Gauss.Four (ends_any last_le)
open Shared.Gauss.Core (leaves_weaken support_fixed)
open Shared.Gauss.Share (leaves_logger)
variable (C : Caps)

abbrev Whole := Pair × State × Book
def begin : Prog Oracle Oracle.Answer (Unit × Whole) := (fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key
def host (x : Call) (σ : Whole) : Prog Oracle Oracle.Answer (x.Reply × Whole) :=
  (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answer C σ.1 x σ.2.1
/-- Each entry of the book stands in the log. -/
def Inside (B : Book) (l : List (Bytes × Bytes)) : Prop := (∀ k, ∀ a ∈ B.opened k, a ∈ l) ∧ B.released ⊆ l
theorem Inside.note {B l l'} (h : Inside B l) (s : l ⊆ l') (x r) : Inside (B.note l'.head? x r) l' := by
  have same : Inside B l' := ⟨fun k a e => s (h.1 k a e), List.Subset.trans h.2 s⟩
  cases x <;> try exact same
  · cases r; · exact same
    refine ⟨fun k a e => ?_, same.2⟩
    simp only [Book.note, update_apply] at e
    split_ifs at e
    exacts [List.mem_of_mem_head? e, same.1 k a e]
  · rcases r with _ | _ | _ <;> try exact same
    exact ⟨same.1, List.append_subset.2 ⟨fun a e => same.1 _ a (Option.mem_toList.1 e), same.2⟩⟩
theorem answer_grows (s x σ) : Leaves (σ.log ⊆ ·.2.log) (answer C s x σ) := by
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · exact leaves_weaken (answer_log C s x hx σ) fun _ e => e ▸ List.Subset.refl _
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  rcases answer_commit C s no j m r p σ with e | ⟨pk, f, hf, e⟩ <;> rw [e]
  · exact List.Subset.refl _
  exact leaves_bind (leaves_true _) fun mu _ => leaves_weaken (hf mu) fun _ e => e ▸ List.subset_cons_self ..
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
theorem stronger : Stronger := fun C new A => by
  refine on_le Oracle.law (fun _ (σ : Pair × State) (u : Whole) => σ = (u.1, u.2.1) ∧ Inside u.2.2 u.2.1.log)
    (fun g F F' H => ?_) (fun g x _ u F F' r H => ?_) (fun g o _ u r => ?_) A
  · simp only [fixed_map, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun s _ => H _ _ _ ⟨rfl, nofun, nofun⟩
  · obtain ⟨rfl, i⟩ := r
    simp only [fixed_map, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun y hy => H _ _ _ ⟨rfl, i.note (support_fixed g (answer_grows C ..) y hy) ..⟩
  · obtain ⟨rfl, i⟩ := r
    have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
    rw [fixed_wins e, fixed_wins e]
    refine pure_le fun ⟨k, hk, w⟩ => (pure_true (@decide_eq_true _ (_) ⟨k, hk, w.imp_left fun ⟨f, hf, ok, n⟩ => ⟨f, hf, ok, ?_⟩⟩)).le
    cases new <;> exact fun c => n (List.map_subset _ i.2 c)

def clash (o : Output) (σ : Whole) : Prog Oracle Oracle.Answer Bool := IdealSigner.clash o (σ.1, { σ.2.1 with log := σ.2.2.released })
theorem message_le (A : Adversary) : (game C .message).chance A ≤
    (game C .mu).chance A + (Game.on Oracle.law begin (host C) clash).chance A := by
  refine last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o σ _ => ?_) A
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  rw [fixed_wins e, fixed_wins e]
  refine pure_le fun ⟨⟨pk, t⟩, hk, w⟩ => ?_
  rcases w with ⟨⟨m, s⟩, hf, ok, new⟩ | w
  swap; · exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inr w⟩)).le
  by_cases c : muAt (fun x => g (.hash x)) pk m ∈ σ.2.2.released.map Prod.snd
  · refine le_add_left (le_of_eq ?_)
    simp only [clash, IdealSigner.clash, show σ.2.1.key = some _ from hk, show o.forgery = some _ from hf, fixed_map, fixed_digest e,
      fixed_mu, PMF.pure_map]
    exact pure_true (@decide_eq_true _ (_) ⟨new, c⟩)
  · exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inl ⟨_, hf, ok, c⟩⟩)).le
theorem answer_logged (s x σ L) (h : Logged (s, σ) L) :
    Leaves (fun r => Logged (s, r.1.2) r.2 ∧ σ.log ⊆ r.1.2.log) ((answer C s x σ).serve (Hop.logger watched) L) := by
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · exact leaves_weaken (leaves_logger watched (answer_log C _ x hx _) L) fun r e => ⟨fun a ha =>
      let ⟨tr, o, p, q, r⟩ := h a (e.1 ▸ ha); ⟨tr, o, p, e.2 q, r⟩, e.1 ▸ List.Subset.refl _⟩
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  rcases answer_commit C s no j m r p σ with e | ⟨pk, f, hf, e⟩ <;> rw [e]
  · exact ⟨h, List.Subset.refl _⟩
  intro o o'
  refine leaves_weaken (leaves_logger watched (hf (take 64 o')) _) fun y e => ⟨fun a ha => ?_, e.1 ▸ List.subset_cons_self ..⟩
  rcases List.mem_cons.1 (e.1 ▸ ha) with rfl | ha
  · exact ⟨take 64 o, o', length_take64 o, e.2 List.mem_cons_self, rfl⟩
  · let ⟨tr, o, p, q, r⟩ := h a ha
    exact ⟨tr, o, p, e.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)), r⟩
theorem clash_le (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (Game.on Oracle.law begin (host C) clash).chance A ≤ v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512) := by
  refine Hop.collide_le Oracle.law _ _ A watched Call.isOracle clash mark
    (fun σ L => Logged (σ.1, σ.2.1) L ∧ Inside σ.2.2 σ.2.1.log) (fun _ => ⟨nofun, nofun, nofun⟩)
    (fun x s L o h => ?_) (fun x σ L _ h => ?_) (fun o σ L h => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y a b _ => ?_) ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) 64 ⟨fun _ _ _ => trivial,
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_answer C _ x _)
        (by omega)))) (leaves_true _), fun o σ _ => Shared.Gauss.Share.calls_lower _ ?_⟩)
  · cases x <;> first | exact fun _ => h | cases o
  · rw [host, serve_map]
    exact leaves_bind (answer_logged C σ.1 x σ.2.1 L h.1) fun _ e => ⟨e.1, h.2.note e.2 ..⟩
  · unfold clash IdealSigner.clash
    split
    swap; · exact nofun
    intro y y' e ap
    obtain ⟨new, old⟩ := @of_decide_eq_true _ (_) e
    obtain ⟨a, ha, eq⟩ := List.mem_map.1 old
    obtain ⟨tr, w, len, mem, e'⟩ := h.1 a (h.2.2 ha)
    have := ap ⟨.hash (tr ++ a.1), w⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) ⟨.hash (take 64 y ++ _), y'⟩
      List.mem_cons_self (e'.symm.trans eq)
    exact new ((List.append_inj (Oracle.hash.inj this) (len.trans (length_take64 y).symm)).2 ▸ List.mem_map_of_mem ha)
  · cases x <;> first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases o
  · cases z <;> first | exact Proof.Up.take_mass _ | cases a
  · unfold clash IdealSigner.clash
    split
    exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Proof.Chain.calls_digest (fun _ => calls_one _) ..) (by omega)), trivial]
end Moulin.IdealSigner.Released.Late
namespace Moulin.IdealSigner.Released
theorem stronger : Stronger := Late.stronger
theorem digests : Digests := fun C A v M hv hM => (Late.message_le C A).trans (add_le_add le_rfl (Late.clash_le C A v M hv hM))
end Moulin.IdealSigner.Released
