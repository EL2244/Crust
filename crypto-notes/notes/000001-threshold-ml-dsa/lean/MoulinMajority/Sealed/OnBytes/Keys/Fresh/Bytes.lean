import MoulinMajority.Sealed.OnBytes.Keys.Fresh.Collide
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.More
import MoulinMajority.Sealed.OnBytes.Keys.Main
import Moulin.Proof.Gauss.Four.Base
/-! # From the process to the game on bytes with key generation -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.Keys.Fresh (sources made makes Broken breaks)
set_option exponentiation.threshold 2100
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem}

def bid : Command (types G Unit) ⊕ Bid → List (Bytes × ℕ × Dig) | .inr (.open _ task period seed) => [(((decodeParts task).getD []).getD 1 [], period, seed)] | _ => []
/-- The kind of the task, the period and the seed of a draw. -/
def spell (s : Source) : Bytes × ℕ × Dig := ([.ofNat 256 (s.1 / 2 ^ 64)], s.1 % 2 ^ 64, s.2)
def keyed : Command (types G Unit) ⊕ Bid → ℕ | .inr (.open _ task ..) => (decide (((decodeParts task).getD []).getD 1 [] = [1])).toNat | _ => 0
def draws (w : Log (onBytes T K G)) (i : Party G) : List (Bytes × ℕ × Dig) := w.events.flatMap fun | .step j _ x _ _ => if j = i then bid x else [] | _ => []
def opened (w : Log (onBytes T K G)) : ℕ := (w.events.map fun | .step _ _ x _ _ => keyed x | _ => 0).sum
/-- No copy, no period and seed twice for one kind of task at a machine, and no more requests to start a key generation than the cap. -/
def Once (w : Log (onBytes T K G)) : Prop :=
  (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∉ w.events) ∧ (∀ i, (draws w i).Nodup) ∧ opened w ≤ G.maxKeys
def Hit (c : Config (onBytes T K G)) : Prop := Once c.log ∧ Broken (RealKem.plain (asRead c)).log
abbrev bytesGame (T : Site) (K : MoulinMajority.Kem) (l : α → Config (onBytes T K G) → Making.Octets G Bool) :=
  Game.on (Making.Octet.law G) (begun (onBytes T K G) G.corrupt <$> (onBytes T K G).setup) (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer l
def hits (A : Threshold.Adversary (onBytes T K G) α) : ℝ := (bytesGame T K fun _ c => pure (@decide (Hit c) (propDecidable _))).chance A
section Par
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (pin : (Party G → Bytes) → Prog Z V Dig) (r : Pinned G → (z : Mixed G) → Prog Z V (Mixed.Ans G z))
def mixed' (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt T K G) (c : Dig) : Mixeds G Prop :=
  (A (begun (onBytes T K G) G.corrupt y).1).serve (answering T K (y.2.2, c)) (begun (onBytes T K G) G.corrupt y).2 >>= fun r => pure (Hit r.2)
def parGame' : Game (Making.Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α :=
  .on ν (Making.drawn T K fun y => pin y.2.2 >>= fun c => pure ((begun (onBytes T K G) G.corrupt y).1, (begun (onBytes T K G) G.corrupt y).2, y.2.2, c))
    (parHost T K r) fun _ s => pure (@decide (Hit s.1) (propDecidable _))
theorem chance_par' (A : Threshold.Adversary (onBytes T K G) α) : (parGame' ν pin r).chance A =
    (lazy ν (Making.drawn T K fun y => pin y.2.2 >>= fun c => (mixed' A y c).via (r (y.2.2, c))) (fun _ => none) True).toReal := by
  rw [parGame', chance_on, ← lazy_decide]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x => ?_)))
  show (pin _ >>= _ >>= _) = _ <$> (pin _ >>= _)
  rw [LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun c => ?_)
  rw [pure_bind, serve_par, bind_map_left, mixed', Hop.via_bind, _root_.map_bind]; rfl
end Par
theorem hits_left (A : Threshold.Adversary (onBytes T K G) α) :
    hits A ≤ (parGame' (Making.Octet.law G) (pinLeft T) fun w => onLeft T w.1 (List.ofFn w.2)).chance A := by
  have := countable_octet (G := G)
  refine on_le _ (fun g c t => t.1 = c ∧ (∀ i, (c.state i).2.pk = t.2.1) ∧ t.2.2 = g (.inl (.inr (.inl (T.cohortIn t.2.1))))) (fun g F F' h => ?_)
    (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · show avg (fixed g (Making.drawn T K fun y => pure (begun (onBytes T K G) G.corrupt y))) F ≤ _
    simp only [Making.drawn, Sessions.mean_draw]
    exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun _ _ => (avg_pure ..).trans_le ((h _ _ (_, _, _) ⟨rfl, fun _ => rfl, rfl⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨_, w⟩ := t
    obtain ⟨rfl, e₁, e₂⟩ := e
    rw [answer_left g w _ e₁ e₂, parHost, Sessions.mean_map]
    exact avg_le_avg fun y m => h _ _ (_, _) ⟨rfl, leaves_at (leaves_via (leaves_answering w x _ e₁) _) y m, e₂⟩
  · rw [e.1]
/-- A start carries the kind, the period and the seed of its bid, a start of key generation comes from a request for one, and a copy that is no refusal comes from a copy. -/
def Carries (i : Party G) (x : Command (types G Unit) ⊕ Bid) (o : Command (types G Unit) ⊕ Order G) : Prop :=
  ((Keys.Fresh.drawn o).map spell).Sublist (bid x) ∧ (makes i o).length ≤ keyed x ∧ ∀ p p', o = .inr (.copy p p') → p = p' ∨ x = .inr (.copy p p')
theorem shape_key {parts : List Bytes} {ρ name} (h : T.shape (G := G) parts = some (.keygen ρ, name)) : parts.getD 1 [] = [1] := by
  unfold Site.shape at h
  split at h
  swap; · cases h
  dsimp only at h
  split_ifs at h
  split at h
  · rename_i e; exact congrArg (fun k => [k]) (Fin.ext e)
  all_goals first | cases h | (split_ifs at h; cases h)
theorem shape_batch {parts : List Bytes} {S key K name} (h : T.shape (G := G) parts = some (.batch S key K, name)) :
    parts.getD 1 [] = [.ofNat 256 (if K.slots = 0 then 2 else 4)] := by
  unfold Site.shape at h
  split at h
  swap; · cases h
  dsimp only at h
  split_ifs at h
  split at h
  · split_ifs at h; cases h
  · rename_i e; split_ifs at h; cases h; exact congrArg (fun k => [k]) (Fin.ext e)
  · rename_i e; split_ifs at h with c; cases h
    exact (congrArg (fun k => [k]) (Fin.ext e)).trans (congrArg (fun n => [Fin.ofNat 256 n]) (if_neg fun v => c.1 (Fin.ext v)).symm)
  · cases h
theorem leaves_carries (i : Party G) (w : Pinned G) (l x) : Leaves (Carries i x) (ordered T w l x) := by
  rcases x with c | b
  · exact ⟨List.nil_sublist _, Nat.zero_le _, nofun⟩
  refine Rule.leaves_bind (P := fun o => Carries i (.inr b) (.inr o)) (leaves_via ?_ _) fun o h => h
  have refused (p) : Carries i (.inr b) (.inr (.copy p p)) := ⟨List.nil_sublist _, Nat.zero_le _, fun _ _ e => by cases e; exact .inl rfl⟩
  cases b with
  | copy => exact ⟨List.nil_sublist _, Nat.zero_le _, fun _ _ e => by cases e; exact .inr rfl⟩
  | feed => exact ⟨List.nil_sublist _, Nat.zero_le _, nofun⟩
  | «open» p task period seed =>
    have sub (k : ℕ) {parts} (e : decodeParts task = some parts) (e' : parts.getD 1 [] = [.ofNat 256 k]) :
        ([((period : ℕ) + 2 ^ 64 * k, seed)].map spell).Sublist (bid (G := G) (.inr (.open p task period seed))) := by
      simp only [bid, e, Option.getD_some, e', List.map_cons, List.map_nil, spell, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt period.2,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt period.2, Nat.zero_add]
      exact .refl _
    simp only [Site.order]
    split
    swap; · exact refused p
    rename_i parts t name e
    split
    swap; · exact refused p
    obtain ⟨q, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e₃, e₄⟩ := Option.map_eq_some_iff.1 e₂
    cases e₄
    split
    · refine ⟨by have := sub 1 e₁ (shape_key e₃); rwa [Nat.mul_one] at this, ?_, nofun⟩
      simp only [keyed, e₁, Option.getD_some, shape_key e₃, decide_true]; exact le_rfl
    · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
      show Carries i (.inr (.open p task period seed)) (.inr (ite _ _ _))
      split
      exacts [⟨sub _ e₁ (shape_batch e₃), Nat.zero_le _, nofun⟩, refused p]
    · exact refused p
def Joined' (c : Config (onBytes T K G) × Pinned G) (t : Kept G × Config (RealKem.real K (T.wire (G := G)))) : Prop :=
  Joined c t ∧ (∀ i, ((sources (RealKem.plain t.2).log i).map spell).Sublist (draws c.1.log i)) ∧ (made (RealKem.plain t.2).log).length ≤ opened c.1.log ∧
  ∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∈ t.2.log.events → p = p' ∨ .step i run (.inr (.copy p p')) y notes ∈ c.1.log.events
theorem hits_right (A : Threshold.Adversary (onBytes T K G) α) :
    (parGame' (turnedLaw G) (pinTurned T) (reading T)).chance A ≤ breaks K T.wire ((relay T K G α).run A) := by
  have := countable_turned (G := G)
  rw [breaks, show RealKem.start'' K T.wire = begun (RealKem.real K T.wire) G.corrupt <$> (RealKem.real K T.wire).setup by unfold RealKem.start'' begun; congr!, comp_on]
  refine on_le _ (fun _ => Joined') (fun g F F' h => ?_) (fun g x c t F F' e h => ?_) (fun g a c t e => ?_) A
  · show _ ≤ avg (fixed g (Making.drawn T K fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((relay T K G α).first (begun (RealKem.real K T.wire) G.corrupt y).1).serve (beneath T K G) (begun (RealKem.real K T.wire) G.corrupt y).2)) F'
    simp only [Making.drawn, Sessions.mean_draw]
    refine avg_le_avg fun u _ => avg_le_avg fun hedge _ => avg_le_avg fun x _ => (avg_pure ..).trans_le ?_
    refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g (Functor.map _ p)) F') ((Common.serve_seq ..).trans
      (congrArg (· >>= _) (serve_directory (fun j => j) _)))).symm
    refine (h _ (_, _, _) (_, _) ⟨⟨?_, fun i run p x y notes u => ?_, rfl⟩, fun i => ?_, ?_, fun i run p p' y n u => ?_⟩).trans_eq (avg_pure ..).symm
    · simp only [asRead, blank, begun, List.map_map]; rfl
    · simp [begun, RealKem.plain] at u
    · rw [show sources _ i = [] from List.flatMap_eq_nil_iff.2 fun e u => by
        simp only [RealKem.plain, begun, List.map_map] at u; obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl]
      exact List.nil_sublist _
    · rw [show made _ = [] from List.flatMap_eq_nil_iff.2 fun e u => by
        simp only [RealKem.plain, begun, List.map_map] at u; obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl]
      exact Nat.zero_le _
    · simp [begun] at u
  · obtain ⟨s, c'⟩ := t
    obtain ⟨c, w⟩ := c
    obtain ⟨⟨e₁, e₂, e₃⟩, e₄⟩ := e
    dsimp only at e₁ e₂ e₃ e₄; subst e₃
    have st : c.state = c'.state := congrArg Config.state e₁
    have sh : c.shared = c'.shared := congrArg Config.shared e₁
    have bad (i) : c.log.Corrupt i ↔ c'.log.Corrupt i := by rw [← Making.asRead_bad, e₁, blank_bad]
    rw [parHost, Sessions.mean_map]
    cases x with
    | oracle z =>
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (Making.host_oracle z _ c')).trans (Sessions.mean_bind ..)).symm
      refine le_of_eq_of_le (Sessions.mean_bind g ((back T w.1 (List.ofFn w.2) z).via Making.turning) _ _) ?_
      exact avg_le_avg fun y _ => (avg_pure ..).trans_le ((h _ (_, _) (_, _) ⟨⟨e₁, e₂, rfl⟩, e₄⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      show avg (PMF.pure _) _ ≤ avg (fixed g (_ <$> (second ((realModel T K G).answer (.corrupt i) c') >>= _))) F'
      rw [Model.answer, if_neg fun u => u.1]
      exact (avg_pure ..).trans_le ((h _ (_, _) (_, _) ⟨⟨e₁, e₂, rfl⟩, e₄⟩).trans_eq (avg_pure ..).symm)
    | ideal b j =>
      show avg (PMF.pure _) _ ≤ avg (fixed g (_ <$> (second ((realModel T K G).answer (.ideal b j) c') >>= _))) F'
      rw [Model.answer]
      simp only [bad, sh]
      split_ifs <;> exact (avg_pure ..).trans_le ((h _ (_, _) (_, _) ⟨⟨e₁, e₂, rfl⟩, e₄⟩).trans_eq (avg_pure ..).symm)
    | step i run x =>
      have started (t) : c.log.Started i run t ↔ c'.log.Started i run t := by rw [← Making.asRead_started, e₁, blank_started]
      have left {o} (f : Making.Follows x o) : o.isLeft = x.isLeft := by
        have := congrArg Sum.isLeft f.1; simpa only [Sum.isLeft_map] using this
      refine le_of_le_of_eq ?_ ((congrArg (fun p => avg (fixed g p) F') (Making.host_step i run x w _ c')).trans (Sessions.mean_bind ..)).symm
      rw [answering]
      have lv := leaves_at (g := g) (leaves_via (leaves_via (Making.leaves_ordered (T := T) w (namesOf (c.state i).1.2) x) (back T w.1 (List.ofFn w.2))) Making.turning)
      have lc := leaves_at (g := g) (leaves_via (leaves_via (leaves_carries (T := T) i w (namesOf (c.state i).1.2) x) (back T w.1 (List.ofFn w.2))) Making.turning)
      by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
      swap
      · rw [if_neg u]
        refine (avg_pure ..).trans_le ((avg_const _ _).symm.trans_le (avg_le_avg fun o m => ?_))
        rw [Model.answer, if_neg fun v => u ⟨fun b => v.1 ((bad i).1 b), fun l t b => v.2.2 (left (lv o m) ▸ l) t ((started t).1 b)⟩]
        refine (h _ (_, _) (_, _) ⟨⟨e₁, e₂, ?_⟩, e₄⟩).trans_eq (avg_pure ..).symm
        simp [noted]
      rw [if_pos u]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      show avg (fixed g (Prog.via _ (_ >>= _))) _ ≤ _
      rw [Hop.via_bind, Making.reading_left, Sessions.mean_bind]
      refine avg_le_avg fun o m => ?_
      rw [Model.answer, if_pos ⟨fun b => u.1 ((bad i).2 b), trivial, fun l t b => u.2 (left (lv o m) ▸ l) t ((started t).2 b)⟩, Hop.via_map, Making.reading_right,
        Sessions.mean_map, Sessions.mean_map]
      refine le_of_le_of_eq ?_ ((avg_bind ..).trans (avg_pure ..)).symm
      show _ ≤ avg (fixed g (second (Prog.serve _ (onOracles (_ <$> acting K T.wire i (c'.state i) o)) _ >>= _))) _
      rw [serve_link, bind_map_left, bind_map_left, second, second, Hop.via_bind, Sessions.mean_bind]
      rw [show acting K T.wire i (c'.state i) o = acting K T.wire i (c.state i) o by rw [st]]
      refine avg_le_avg fun y my => (h _ (_, _) (noted (w.1, List.ofFn w.2, fun i => namesOf (c.state i).1.2) i (some (y.1.1, [])),
        stepped c' i run o (y.1.1, []) (((c'.state i).1.1, y.1.2), y.2) c'.shared)
        ⟨⟨?_, fun j k p z v notes u => ?_, ?_⟩, fun j => ?_, ?_, fun j k p p' z n v => ?_⟩).trans_eq (avg_pure (some (y.1.1, []), stepped c' i run o (y.1.1, []) (((c'.state i).1.1, y.1.2), y.2) c'.shared)
          fun a => F' (a.1, noted (w.1, List.ofFn w.2, fun i => namesOf (c.state i).1.2) i a.1, a.2)).symm
      · have ev : c.log.events.map _ = c'.log.events.map blankEvent := congrArg (·.log.events) e₁
        have pb : c.log.pub = c'.log.pub := congrArg (·.log.pub) e₁
        simp only [asRead, blank, stepped, Log.add, List.map_cons, blankEvent, (lv o m).1, ev, pb, st, sh]
      · rcases List.mem_cons.1 (mem_plain.1 u) with v | v
        · cases v; exact (lv _ m).2 _ _ rfl
        · exact e₂ _ _ _ _ _ _ (mem_plain.2 v)
      · refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        by_cases q : j = i
        · subst q; simp only [noted, stepped, update_self]
          exact (leaves_at (leaves_via (acting_keeps j (c.state j) o) _) y my).2.symm
        · simp only [noted, stepped]; rw [update_of_ne q, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]
      · show (((if i = j then Keys.Fresh.drawn o else []) ++ sources (RealKem.plain c').log j).map _).Sublist ((if i = j then bid x else []) ++ draws c.log j)
        rw [List.map_append]
        refine List.Sublist.append ?_ (e₄.1 j)
        split_ifs
        exacts [(lc o m).1, .refl _]
      · show (makes i o ++ made (RealKem.plain c').log).length ≤ keyed x + opened c.log
        rw [List.length_append]; exact add_le_add (lc o m).2.1 e₄.2.1
      · rcases List.mem_cons.1 v with v | v
        · cases v
          exact ((lc _ m).2.2 _ _ rfl).imp_right fun e : x = _ => by rw [← e]; exact List.mem_cons_self ..
        · exact (e₄.2.2 _ _ _ _ _ _ v).imp_right (.tail _)
  · obtain ⟨s, c'⟩ := t
    obtain ⟨⟨e₁, e₂, -⟩, e₄, e₅, e₆⟩ := e
    have k := blank_like c' e₂
    refine pure_mono fun v => ⟨⟨fun i run p p' y n m => (e₆ _ _ _ _ _ _ (mem_plain.1 m)).resolve_right (v.1.1 _ _ _ _ _ _),
      fun i => ((v.1.2.1 i).sublist (e₄ i)).of_map _, e₅.trans v.1.2.2⟩, ?_⟩
    have := v.2
    dsimp only at e₁
    rw [e₁] at this
    simpa only [Broken, Caps, k.ran, k.ages] using this
/-- No process runs, and no step carries an identifier. -/
def Idle' (c : Config (onBytes T K G)) : Prop := (∀ i, (c.state i).1.2.procs = fun _ => none) ∧ ∀ i r x y n, .step i r x y n ∈ c.log.events → y.mark = none
theorem idle_mixed' (A : Threshold.Adversary (onBytes T K G) α) {y : Dealt T K G} (c) (n : ¬ (T.setting y.2.2).Apart) (h : Idle' (begun (onBytes T K G) G.corrupt y).2) :
    Leaves (¬ ·) (mixed' A y c) := by
  refine Rule.leaves_bind (Hop.leaves_serve (Inv := Idle') _ (fun x g h => ?_) _ _ h) fun r v => ?_
  · cases x with
    | oracle z => exact fun _ => h
    | corrupt i => exact h
    | ideal b j => exact h
    | step i run x =>
      rw [answering]; split_ifs
      swap; · exact h
      refine fun _ => Rule.leaves_bind (leaves_via (idle_order n _ x) _) fun o u => Rule.leaves_bind (P := fun y => y.1.1.mark = none ∧ y.1.2.procs = fun _ => none)
        (leaves_via ?_ _) fun y v => ⟨fun j => ?_, fun j r x' y' n' m => ?_⟩
      · rcases o with c | b
        · cases c <;> exact ⟨rfl, h.1 i⟩
        obtain ⟨p, p', rfl⟩ | ⟨p, y, rfl⟩ := u b rfl
        · refine ⟨rfl, ?_⟩; simp [h.1 i]
        · simp only [acting, Desk.step, Desk.give, h.1 i]; exact ⟨rfl, h.1 i⟩
      · by_cases q : j = i
        · subst q; simp only [stepped, update_self]; exact v.2
        · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ q]; exact h.1 j
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact v.1
        · exact h.2 _ _ _ _ _ m
  · have none' {i run x} {y : Said G} {n} (m : .step i run x y n ∈ (RealKem.plain (asRead r.2)).log.events) : y.mark = none := by
      obtain ⟨z, m, q⟩ := List.mem_map.1 (mem_plain.1 m)
      cases z <;> cases q; exact v.2 _ _ _ _ _ m
    have no (t rid) : ¬ Ran (RealKem.plain (asRead r.2)).log t rid := fun ⟨_, _, _, _, _, _, m, e⟩ => by cases (none' m).symm.trans e
    rintro ⟨-, ⟨j, rid, u⟩ | u⟩
    · refine u ((congrArg List.Nodup (List.filterMap_eq_nil_iff.2 fun e m => ?_)).mpr List.nodup_nil)
      rcases e with ⟨_, _, _, ⟨_, _, _ | _, _, _⟩, _⟩ | _
      exacts [rfl, (nomatch none' m), rfl]
    · exact u ⟨by simp [no], by simp [no]⟩
theorem hits_le (hG : G.Ok) (A : Threshold.Adversary (onBytes T K G) α) : hits A ≤ breaks K T.wire ((relay T K G α).run A) + 1 / 2 ^ 1900 := by
  refine (hits_left A).trans (le_trans ?_ (add_le_add (hits_right A) le_rfl))
  rw [chance_par', chance_par', ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 2 ^ 1900 by positivity), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (bind_le fun u => bind_le fun hedge => bind_le fun x => ?_)
  by_cases a : (T.setting (RealKem.publicKeys K x)).Apart
  · refine (Making.swaps G T _ hG a _).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [← Making.lazy_turning]
    exact congrArg (fun p => lazy (turnedLaw G) p (fun _ => none) True) (pin_turned _ _)
  · refine le_trans (le_of_eq (lazy_none _ ?_ _)) zero_le
    refine fun c => leaves_via (idle_mixed' A c a ⟨fun _ => rfl, fun i r x y n m => ?_⟩) _
    simp [begun] at m
theorem steady_kept (hG : G.Ok) (x) {c : Config (onBytes T K G)} (h : Steady (RealKem.plain (asRead c))) :
    Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer x c) 0 fun y => Steady (RealKem.plain (asRead y.2)) := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => h), .ret h]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) ((onBytes T K G).step i run x v (c.state i)) 0 fun y => y.2.1.2.Fit (fun _ _ => True) i ∧ ∀ z ∈ y.1.1.mark, z.1.Ok :=
      (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun o _ =>
        Pay.map _ ((((desk_keeps (W := T.wire) hG (h.2.1 i) o).via fun _ => Pay.free _).serve (fun _ _ => Pay.free _) _).via fun _ => Pay.free _)).via fun _ => Pay.free _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      ⟨fun j m => (List.mem_cons.1 m).elim nofun (h.1 j), fun j => ?_, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim (fun e' => ?_) fun m => h.2.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩
    · by_cases e : j = i
      · subst e; simpa only [RealKem.plain, asRead, update_self] using u.1
      · have := h.2.1 j
        simp only [RealKem.plain, asRead] at this ⊢
        rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at this
        exact this
    · obtain ⟨y, l'⟩ := y; cases e'; exact u.2 _ e
/-- Each run of A meets Once. -/
def Always (A : Threshold.Adversary (onBytes T K G) α) : Prop := ∀ g, ∀ y ∈ (fixed g (begun (onBytes T K G) G.corrupt <$> (onBytes T K G).setup)).support,
  ∀ r ∈ (fixed g ((A y.1).serve (Model.static fun c => c.T - 1 : Model (onBytes T K G)).answer y.2)).support, Once r.2.log
theorem reach_eq' (win : Goal (layered (T.wire (G := G))) α) (A) : reach T K win A = (bytesGame T K fun a g => (fun b => decide b) <$>
    ((· ∨ RealKem.Twice K T.wire (asRead g)) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) []))).chance A := by
  rw [reach, Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
  simp only [Hop.play, _root_.map_bind]
/-- A goal is reached within the budget and the caps, or by a break. -/
theorem within (hG : G.Ok) (p : α → Config (layered (T.wire (G := G))) → Prog (Oracle G) (Oracle.Ans G) Prop) (P : α → Log (layered (T.wire (G := G))) → Prop)
    {A : Threshold.Adversary (onBytes T K G) α} (h : Always A) :
    reach T K (fun a g => p a g >>= fun v => pure (v ∧ P a g.log)) A ≤ reach T K (fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Budget g.log ∧ Capped g.log)) A + hits A := by
  have := countable_octet (G := G)
  have one : reach T K (fun a g => p a g >>= fun v => pure (v ∧ P a g.log)) A ≤ (bytesGame T K fun a g => (fun b => @decide ((b ∧ P a (RealKem.plain (asRead g)).log ∧ Once g.log) ∨
      RealKem.Twice K T.wire (asRead g)) (propDecidable _)) <$> (p a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) [])).chance A := by
    rw [reach_eq', chance_on, chance_on]
    have cut (a b : ℝ≥0∞) (u : a ≤ 1 * b + lazy (Making.Octet.law G) (pure false) (fun _ => none) true + 0) : a ≤ b := by simpa [lazy_pure] using u
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cut _ _ (lazy_le _ _ _ _ 1 0 fun g => ?_))
    rw [one_mul, add_zero, Hop.play, Hop.play, fixed_bind, fixed_bind, bind_true, bind_true]
    refine le_add_right (avg_le_avg fun y my => ?_)
    rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine avg_le_avg fun r mr => le_of_eq ?_
    simp only [eq_true (h g y my r mr), and_true, bind_pure_comp, Hop.via_map, Functor.map_map]
    congr!
  refine one.trans ?_
  rw [reach_eq', hits]
  refine Shared.Gauss.Four.last_le _ (fun _ c => Steady (RealKem.plain (asRead c))) (fun g y m => ?_) (fun g x c s y m => (steady_kept hG x s).support g y m) (fun g a c s => ?_) A
  · refine Pay.support (w := fun _ => 0) (n := 0) (P := fun y : Making.Start T K G × Config (onBytes T K G) => Steady (RealKem.plain (asRead y.2))) (.map _ ?_) g y m
    refine Pay.via (w := fun _ => 0) ?_ fun _ => Pay.free _
    exact Pay.bind (n := 0) (m := 0) (P := fun y => ∀ i, (y.2.1 i).2 = {})
      (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => rfl) fun y u =>
      Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret ⟨fun j v => by
        obtain ⟨k, v, e⟩ := List.mem_map.1 ((Making.asRead_bad ..).1 (RealKem.plain_corrupt.1 v)); cases e; exact mem_toList.1 v,
        fun i => by show Desk.Fit _ i (y.2.1 i).2; rw [u i]; exact ⟨fun _ _ v => (by cases v), fun _ v => by cases v⟩,
        fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by simp [RealKem.plain, asRead, begun] at v⟩
  by_cases f : Hit c
  · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (by rw [fixed_pure, @decide_eq_true _ (propDecidable _) f]; exact (PMF.pure_apply_self _).symm))
  refine le_add_right ?_
  simp only [Common.via_bind, Common.via_pure, ← bind_pure_comp, fixed_bind, fixed_pure, PMF.bind_apply, pure_bind, LawfulMonad.bind_assoc]
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_mono fun v => v.imp_left fun v => ⟨v.1, v.2.1, ?_, ?_, fun i run q x y n m => ?_⟩)
  · refine budget_of hG (e := fun _ => 0) (fun ρ u => ?_) s fun t rid _ => (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ u => f ⟨v.2.2, .inl ⟨j, rid, u⟩⟩)).le
    have := ((hG.2 ρ).2.2.resolve_left u.ne_empty).1
    unfold Setup.f; omega
  · exact not_not.1 fun u => f ⟨v.2.2, .inr u⟩
  · obtain ⟨z, -, q⟩ := List.mem_map.1 (mem_plain.1 m)
    rcases z with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q
end MoulinMajority.Sealed.OnBytes.Keys.Making.Fresh
