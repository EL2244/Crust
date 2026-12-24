import Graupel.Proof.LastMessage.EndUnseen
import Graupel.Proof.OneMore.EndSplit
import Graupel.Statement.LastMessage.SignBox
open Common.Hop Graupel.Proof.Hops
/-! # Graupel: the game with its notes, and two states that differ in the writes of one attempt -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (G : (z : Inner) → z.Ans) (k : Plain)

/-! ## The game with the last writer of each point, the picked points and the locks that answered -/
structure Ghost where (own : Owners) (picks : Name → Option Bytes) (locked : List Name)
def pickAt (y : Fin 16 → Bytes) : Lock.Stage (Vec 5 Fq) → Option Bytes | .ready _ a _ => some (y a.pick) | _ => none
theorem pickAt_staged (y h) : pickAt y (staged h) = h.map fun h => y h.2.1.pick := by cases h <;> rfl
def Ghost.opened (w : Ghost) (τ : Name) (y : Fin 16 → Bytes) (p : Option Bytes) : Ghost :=
  ⟨w.own.put y τ, update w.picks τ p, w.locked⟩
def noted (s : Board E) (w : Ghost) : (x : Call Inner (Fin 8)) → InReply x → Tries E.Block → Ghost
  | .use (.moment y), some v, t => y.m.elim w fun m => let c := y.cells k.pk.A (muOf (seen G (vis s.2)) k.pk m) v.1
      w.opened y.τ c (pickAt c (t.stage y.τ))
  | .use (.lock y), some _, _ => { w with locked := y.τ :: w.locked }
  | _, _, _ => w
abbrev Full := Board E × Ghost
def watched (x : Call Inner (Fin 8)) (s : Full E) : PMF (InReply x × Full E) :=
  (answers C E G k true x s.1).map fun r => (r.1, r.2, noted E G k s.1 s.2 x r.1 r.2.1)
theorem noted_locked (s w x r t) : (noted E G k s w x r t).locked = (gotLock x r).toList ++ w.locked := by
  rcases x with _ | _ | y | y <;> try rfl
  · rcases r with _ | v
    · rfl
    · simp only [noted]; cases y.m <;> rfl
  · cases r <;> rfl
theorem watched_moves (x s) : ∀ r ∈ (watched C E G k x s).support,
    ((∀ τ, s.1.1.stage τ ≠ .new → r.2.1.1.stage τ ≠ .new) ∧ (∀ τ, s.1.1.stage τ = .over → r.2.1.1.stage τ = .over) ∧
      r.2.2.locked = (gotLock x r.1).toList ++ s.2.locked ∧ ∀ τ ∈ gotLock x r.1, ∃ n a z, s.1.1.stage τ = .ready n a z) ∧
    s.1.1.used.length ≤ r.2.1.1.used.length ∧
    ((r.2.1.1.mus = s.1.1.mus ∧ r.2.1.2 = s.1.2 ∧ r.2.2.own = s.2.own ∧ r.2.2.picks = s.2.picks ∧
      ∀ y, x = .use (.moment y) → y.m = none ∨ HEq r.1 (none : InReply (.use (.moment y)))) ∨
    ∃ y m w h b, x = .use (.moment y) ∧ y.m = some m ∧ HEq r.1 (some (w, Option.map (·.2.1.v) h) : InReply (.use (.moment y))) ∧
      Ready C y s.1.1 b ∧ let mu := muOf (seen G (vis s.1.2)) k.pk m; let c := y.cells k.pk.A mu w
      r.2.1.1 = s.1.1.opened y mu h ∧ Wrote true s.1.2 r.2.1.2 c ∧ r.2.2 = s.2.opened y.τ c (h.map fun h => c h.2.1.pick)) := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
  obtain ⟨old, up, ⟨a, b, c⟩ | ⟨y, m, w, h, rfl, e, u, ⟨b, ready⟩, a, c⟩⟩ := answers_moves C E G k true x s.1 r hr
  · refine ⟨⟨old.1, old.2.1, noted_locked .., old.2.2⟩, up, .inl ⟨a, b, ?_⟩⟩
    refine and_assoc.1 ⟨?_, c⟩
    rcases x with _ | _ | y | _ <;> try exact ⟨rfl, rfl⟩
    · obtain ⟨_ | v, _⟩ := r
      · exact ⟨rfl, rfl⟩
      · rcases c y rfl with e | e
        · simp only [noted, e, Option.elim, and_self]
        · cases e
    · obtain ⟨_ | v, _⟩ := r <;> exact ⟨rfl, rfl⟩
  · refine ⟨⟨old.1, old.2.1, noted_locked .., old.2.2⟩, up, .inr ⟨y, m, w, h, b, rfl, e, u, ready, a, c, ?_⟩⟩
    have u := eq_of_heq u
    simp only [u, noted, e, Option.elim, a, Tries.opened, update_self, pickAt_staged]
/-- The state after a moment that showed r, with the tables T. -/
def next {x : Open} (s : Full E) (mu : Bytes) (r : Vec 6 Fq × Option Held) (T : Covers) : InReply (.use (.moment x)) × Full E :=
  let y := x.cells k.pk.A mu r.1
  (some (r.1, r.2.map (·.2.1.v)), (s.1.1.opened x mu r.2, T), s.2.opened x.τ y (r.2.map fun h => y h.2.1.pick))
theorem avg_opened (good : Apart k.pk.A) {x : Open} {b m} (s : Full E) (h : Ready C x s.1.1 b) (e : x.m = some m) (F) :
    avg (watched C E G k (.use (.moment x)) s) F = let v := seen G (vis s.1.2); let mu := muOf v k.pk m; let y := x.cells k.pk.A mu
      .ofReal most * (avg values fun o => avg values fun u =>
        avg (after k.pk.A k.T (swap v o u) (ballsOf v (swap v o u)) (outcome E k x b true)) fun r =>
          F (next E k s mu r (first v s.1.2.1 (y r.1) o u, s.1.2.2.put (y r.1) u))) +
      .ofReal (1 - most) * avg values fun o => avg (after k.pk.A k.T o (ballsOf v o) (outcome E k x b false)) fun r =>
        F (next E k s mu r (erase s.1.2.1 (y r.1), s.1.2.2.put (y r.1) o)) := by
  obtain ⟨⟨t, s⟩, w⟩ := s
  rw [watched, answers, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E true k).hash s) (yields_vis _ _), fixed_bind,
    fixed_twin, Core.avg_map, avg_bind', avg_bind', avg_coin most_pos.le most_lt.le, (avg_opening E G good ..).1,
    (avg_opening E G good ..).2]
  simp only [fixed_pure, avg_pure, noted, e, Option.elim, Tries.opened, update_self, pickAt_staged, next]
theorem first_off {v T y o u z} (h : ¬ ∃ j, y j = z) : first v T y o u z = T z := by
  rcases a : firstGood (ballsOf v o) with _ | j
  · rw [first_else (.inl a)]; exact put_off h
  rcases b : firstGood (ballsOf v u) with _ | j'
  · rw [first_else (.inr b)]; exact put_off h
  · rw [first_both a b]; exact (update_of_ne (fun n => h ⟨_, n.symm⟩) ..).trans (erase_off h)
theorem vis_erase (s : Covers) (y o) : vis (erase s.1 y, s.2.put y o) = (vis s).put y o := vis_moved false s y o

/-! ## Events -/
def event (P : Full E → Bytes → Prop) (o : Output) (s : Full E) : ℝ≥0∞ :=
  if Won (seen G (vis s.1.2)) k.pk s.1.1.mus (P s) o then 1 else 0
/-- The attempt τ named the point last, and d says whether the point is written. If late holds, the lock of τ answered
and τ picked another point. Otherwise the lock did not answer. -/
def hit (late : Bool) (τ : Name) (d : Bool) := event E G k fun s z => s.2.own z = some τ ∧
  (if late then τ ∈ s.2.locked ∧ s.2.picks τ ≠ some z else τ ∉ s.2.locked) ∧ (s.1.2.1 z).isSome = d
variable {E G k}
theorem event_zero {P o s} (h : ∀ z, ¬ P s z) : event E G k P o s = 0 := if_neg fun ⟨_, _, u⟩ => h _ u.2.2
variable (E G k) (τ : Name)
theorem hit_locked (d p s) (h : τ ∈ s.2.locked) : val (watched C E G k) (hit E G k false τ d) p s = 0 :=
  SetAt.val_dead (fun s : Full E => τ ∉ s.2.locked) (fun x s h r hr => not_not.2 ((watched_moves C E G k x s r hr).1.2.2.1 ▸
    List.mem_append_right _ (not_not.1 h))) (fun _ _ h => event_zero fun _ u => h u.2.1) p s (not_not.2 h)
theorem hit_never (d p s) (done : s.1.1.stage τ = .over) (h : τ ∉ s.2.locked) : val (watched C E G k) (hit E G k true τ d) p s = 0 := by
  refine SetAt.val_dead (fun s : Full E => ¬ (s.1.1.stage τ = .over ∧ τ ∉ s.2.locked)) (fun x s h r hr => not_not.2 ?_)
    (fun _ _ h => event_zero fun _ u => (not_not.1 h).2 u.2.1.1) p s (not_not.2 ⟨done, h⟩)
  obtain ⟨done, h⟩ := not_not.1 h
  obtain ⟨⟨-, a, b, c⟩, -⟩ := watched_moves C E G k x s r hr
  refine ⟨a τ done, fun m => (List.mem_append.1 (b ▸ m)).elim (fun m => ?_) h⟩
  obtain ⟨_, _, _, e⟩ := c τ (Option.mem_toList.1 m)
  cases done.symm.trans e
/-- The points that τ named last are unwritten, apart from its pick if late holds. -/
def Blank (late : Bool) (T : Cover) (g : Ghost) : Prop := ∀ z, g.own z = some τ → (late → g.picks τ ≠ some z) → T z = none
variable {τ} in
theorem Blank.other {late T T' g} (h : Blank τ late T g) {τ' y p} (n : τ' ≠ τ)
    (w : ∀ z, (¬ ∃ j, y j = z) → T' z = T z) : Blank τ late T' (g.opened τ' y p) := fun z u v => by
  simp only [Ghost.opened, Owners.put, update_of_ne n.symm] at u v
  split_ifs at u with c
  · exact (n (Option.some.inj u)).elim
  · exact (w z c).trans (h z u v)
theorem hit_blank (late p s) (old : s.1.1.stage τ ≠ .new) (h : Blank τ late s.1.2.1 s.2) :
    val (watched C E G k) (hit E G k late τ true) p s = 0 := by
  refine SetAt.val_dead (fun s : Full E => ¬ (s.1.1.stage τ ≠ .new ∧ Blank τ late s.1.2.1 s.2))
    (fun x s h r hr => not_not.2 ?_) (fun _ _ h => event_zero fun z u => ?_) p s (not_not.2 ⟨old, h⟩)
  · obtain ⟨old, h⟩ := not_not.1 h
    obtain ⟨⟨a, -⟩, -, ⟨-, b, c, d, -⟩ | ⟨y, m, w, q, b, rfl, -, -, ready, -, e, e'⟩⟩ := watched_moves C E G k x s r hr
    · exact ⟨a τ old, fun z u v => b ▸ h z (c ▸ u) (d ▸ v)⟩
    · exact ⟨a τ old, e' ▸ h.other (fun n => old (n ▸ ready.2.1)) fun z c => (e.1 z c).1⟩
  · have := u.2.2
    rw [(not_not.1 h).2 z u.1 fun l => by have := u.2.1; rw [if_pos l] at this; exact this.2] at this; cases this

/-! ## Two states that show the same -/
variable {E} in
structure Twin (late : Bool) (s s' : Full E) : Prop where
  (blocks : s.1.1.blocks = s'.1.1.blocks) (used : s.1.1.used = s'.1.1.used) (mus : s.1.1.mus = s'.1.1.mus)
  (stage : ∀ τ', τ' ≠ τ ∨ late → s.1.1.stage τ' = s'.1.1.stage τ') (old : s.1.1.stage τ ≠ .new) (old' : s'.1.1.stage τ ≠ .new)
  (done : s.1.1.stage τ = .over → s'.1.1.stage τ = .over)
  (seen : vis s.1.2 = vis s'.1.2) (own : s.2.own = s'.2.own) (locked : s.2.locked = s'.2.locked)
  (picks : late → s.2.picks τ = s'.2.picks τ) (flag : Blank τ late s'.1.2.1 s'.2)
theorem twin_step (good : Apart k.pk.A) (late : Bool) (x) (s s' : Full E)
    (hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ ∨ late ∨ s.1.1.stage τ = .over) (F F') (h : Twin τ late s s')
    (u : ∀ r t t', Twin τ late t t' → F (r, t) ≤ F' (r, t')) : avg (watched C E G k x s) F ≤ avg (watched C E G k x s') F' := by
  obtain ⟨⟨t, s⟩, w⟩ := s; obtain ⟨⟨t', s'⟩, w'⟩ := s'
  have same := h
  obtain ⟨hb, hu, hm, hs, old, old', done, hv, ho, hl, hp, flag⟩ := h
  dsimp only at hb hu hm hs old old' done hv ho hl hp hx
  have put {τ'} (a) (τ'') (n : τ'' ≠ τ ∨ late) : update t.stage τ' a τ'' = update t'.stage τ' a τ'' := by
    by_cases e : τ'' = τ'
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, hs _ n]
  have shut {τ'} {a} : update t.stage τ' a τ = .over → update t'.stage τ' a τ = .over := by
    by_cases e : τ = τ'
    · rw [e, update_self, update_self]; exact id
    · rw [update_of_ne e, update_of_ne e]; exact done
  rcases x with z | nb | x | x
  · simp only [watched, answers, serve_ora, fixed_map, Core.avg_map, twin, End.twin, hv]
    exact avg_le_avg fun r _ => u _ _ _ same
  · simp only [watched, answers, serve_more, fixed_map, Core.avg_map, twin, End.twin, ← hb]
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.avg_map]
      exact avg_le_avg fun r _ => u _ _ _ ⟨congrArg (· ++ _) hb, hu, hm, hs, old, old', done, hv, ho, hl, hp, flag⟩
    · simp only [fixed_pure, avg_pure]; exact u _ _ _ same
  · by_cases ready : ∃ b, Ready C x t b
    · obtain ⟨b, r⟩ := ready
      have n : x.τ ≠ τ := fun e => old (e ▸ r.2.1)
      have r' : Ready C x t' b := ⟨hb ▸ r.1, hs _ (.inl n) ▸ r.2.1, hu ▸ r.2.2⟩
      cases m : x.m with
      | none =>
        simp only [watched, answers, serve_split _ _ _ _ r m, serve_split _ _ _ _ r' m, fixed_map, Core.avg_map, twin,
          End.twin, noted, m, Option.elim]
        exact avg_le_avg fun _ _ => u _ _ _ ⟨hb, congrArg (_ :: ·) hu, hm, put _, update_ne nofun old, update_ne nofun old', shut,
          hv, ho, hl, hp, flag⟩
      | some m' =>
        rw [avg_opened C E G k good ((t, s), w) r m, avg_opened C E G k good ((t', s'), w') r' m]
        simp only [← hv]
        have step (mu q T T') (a : vis T = vis T') (b : ∀ z, (¬ ∃ j, x.cells k.pk.A mu q.1 j = z) → T'.1 z = s'.1 z) :
            F (next E k (x := x) ((t, s), w) mu q T) ≤ F' (next E k (x := x) ((t', s'), w') mu q T') := by
          have fl : Blank τ late T'.1 (w'.opened x.τ (x.cells k.pk.A mu q.1)
            (q.2.map fun h => x.cells k.pk.A mu q.1 h.2.1.pick)) := Blank.other (T := s'.1) (g := w') flag n b
          simp only [next]
          exact u _ _ _ ⟨hb, congrArg (_ :: ·) hu, congrArg (_ :: ·) hm, put _, update_ne (staged_ne _) old, update_ne (staged_ne _) old',
            shut, a, congrArg (Owners.put · _ _) ho, hl, fun l => (update_of_ne n.symm ..).trans ((hp l).trans
              (update_of_ne n.symm ..).symm), fl⟩
        refine add_le_add (mul_le_mul_right (avg_le_avg fun o _ => avg_le_avg fun v _ => avg_le_avg fun q _ =>
          step _ _ _ _ ?_ fun z c => first_off c) _) (mul_le_mul_right (avg_le_avg fun o _ => avg_le_avg fun q _ =>
          step _ _ _ _ ?_ fun z c => erase_off c) _)
        · rw [vis_first _ s (cells_inj good ..), vis_first _ s' (cells_inj good ..), hv]
        · rw [vis_erase, vis_erase, hv]
    · have no : ∀ b, ¬ Ready C x t' b := fun b r => ready ⟨b, hb ▸ r.1, hs _ (.inl fun e => old' (e ▸ r.2.1)) ▸ r.2.1, hu ▸ r.2.2⟩
      simp only [watched, answers, serve_refused _ _ _ _ (not_exists.1 ready), serve_refused _ _ _ _ no, fixed_pure,
        Core.avg_map, avg_pure]
      exact u _ _ _ same
  · have e : t.stage x.τ = t'.stage x.τ := by
      rcases hx x rfl with c | c | c
      exacts [hs _ (.inl c), hs _ (.inr c), if n : x.τ = τ then n ▸ c.trans (done c).symm else hs _ (.inl n)]
    by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := r
      simp only [watched, answers, serve_lock _ _ _ _ r, serve_lock _ _ _ _ (e ▸ r), fixed_map, Core.avg_map]
      exact avg_le_avg fun _ _ => u _ _ _ ⟨hb, hu, hm, put _, update_ne nofun old, update_ne nofun old', shut, hv, ho,
        congrArg (_ :: ·) hl, hp, flag⟩
    · have r' (n a z) : t.stage x.τ ≠ .ready n a z := fun c => r ⟨n, a, z, c⟩
      simp only [watched, answers, serve_locked _ _ _ _ r', serve_locked (t := t') _ _ _ _ (e ▸ r'), fixed_pure,
        Core.avg_map, avg_pure]
      exact u _ _ _ same
theorem twin_le (good : Apart k.pk.A) (late : Bool) (p : Prog (Call Inner (Fin 8)) InReply Output) : ∀ s s', Twin τ late s s' →
    val (watched C E G k) (hit E G k late τ true) p s ≤ val (watched C E G k) (hit E G k late τ false) p s' := by
  induction p with
  | ret o =>
    intro s s' h
    rw [val_ret, val_ret, hit, hit, event, event, ← h.seen, ← h.mus]
    by_cases a : Won (seen G (vis s.1.2)) k.pk s.1.1.mus (fun z => s.2.own z = some τ ∧
      (if late then τ ∈ s.2.locked ∧ s.2.picks τ ≠ some z else τ ∉ s.2.locked) ∧ (s.1.2.1 z).isSome = true) o
    swap; · rw [if_neg a]; exact zero_le
    obtain ⟨f, e, b, c, d, g, -⟩ := id a
    rw [if_pos a]
    refine (if_pos ⟨f, e, b, c, h.own ▸ d, ?_, ?_⟩).ge
    · cases late
      exacts [h.locked ▸ g, h.locked ▸ h.picks rfl ▸ g]
    · rw [h.flag _ (h.own ▸ d) fun l => ?_]; · rfl
      rw [if_pos l] at g; exact h.picks l ▸ g.2
  | draw q f ih => intro s s' h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s s' h
  | ask x f ih =>
    intro s s' h
    rw [val_ask, val_ask]
    by_cases hx : ∀ y, x = .use (.lock y) → y.τ ≠ τ ∨ late ∨ s.1.1.stage τ = .over
    · exact twin_step C E G k τ good late x s s' hx _ _ h fun r t t' => ih r t t'
    · obtain ⟨y, rfl, e, l, n⟩ : ∃ y, x = .use (.lock y) ∧ y.τ = τ ∧ late = false ∧ s.1.1.stage τ ≠ .over := by simpa using hx
      subst e l
      obtain ⟨⟨t, T⟩, w⟩ := s
      obtain ⟨a, b, c, r⟩ : ∃ n a z, t.stage y.τ = .ready n a z := by
        cases q : t.stage y.τ
        exacts [(h.old q).elim, ⟨_, _, _, rfl⟩, (n q).elim]
      refine le_trans (le_of_eq ?_) zero_le
      simp only [watched, answers, serve_lock _ _ _ _ r, fixed_map, Core.avg_map]
      exact (congrArg _ (funext fun _ => hit_locked C E G k y.τ _ _ _ List.mem_cons_self)).trans (avg_const ..)
end Graupel.Proof.Sign.Once
