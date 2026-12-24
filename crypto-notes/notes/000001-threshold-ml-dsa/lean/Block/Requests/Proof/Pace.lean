import Block.Requests.Proof.Turn
/-! # All attempts of a round, one after the other -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {bad : ℕ → Prop} {i n k : ℕ} {o : Order} {a : Slot} {Go : Prop} {r r₀ : Config (scheme Q)}

theorem run_inj {n n' x x'} (e : run n x = run n' x') : n = n' ∧ x = x' := by
  have f (n x) : run n x / (kit.m + 1) = n ∧ run n x % (kit.m + 1) = x.elim 0 (·.val + 1) := by
    rcases x with _ | a
    · exact ⟨Nat.mul_div_cancel_left _ (Nat.succ_pos _), Nat.mul_mod_right ..⟩
    · have := Nat.succ_lt_succ a.2
      exact ⟨by rw [run, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt this]; rfl, by rw [run, Nat.mul_add_mod, Nat.mod_eq_of_lt this]; rfl⟩
  refine ⟨(f n x).1.symm.trans (e ▸ (f n' x').1), ?_⟩
  have := (f n x).2.symm.trans (e ▸ (f n' x').2)
  rcases x with _ | a <;> rcases x' with _ | a' <;> first | rfl | cases this | exact congrArg some (Fin.ext (Nat.succ.inj this))
def applied (bad : ℕ → Prop) (i : ℕ) (l : Acts) (B : Board rounds) : Board rounds := l.foldl (fun B y => (B.act bad i y).2) B
theorem serve_pass (y : Move (scheme Q)) : (pass y).serve (model Q).answer r = (model Q).answer y r := serve_call ..
theorem push_one {x P} (c : r.log.Corrupt = bad) (g : ¬ r.log.Corrupt i ∧ (model Q).allows r.log i k x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i k c))
    (h : r.shared.2.heads = []) (t : Leaves P (caught ((r.state i).step i k x)) ∧ Twin Mild (fun _ _ => True) NoKey ((r.state i).step i k x) ((r.state i).step i k x)) :
    Sim (fun ρ ρ' => P ρ ∧ ρ'.1.2 = ρ.1.map (Act.head rounds) ∧ ∃ out notes, (∀ y, .key y ∉ notes) ∧ ρ'.2 = ⟨r.log.add (.step i k x out notes),
        update r.state i ρ.2, r.shared.1, { applied bad i ρ.1 r.shared.2 with heads := [] }⟩)
      (caught ((r.state i).step i k x)) ((pushed i k x).serve (model Q).answer r) := by
  refine (Sim.leaves ?_ t.1).mono fun _ _ t => ⟨t.2, t.1⟩
  rw [caught_eq, pushed, serve_seq, serve_pass, one_step c g]
  refine .sure () ?_
  show Sim _ _ ((_ <$> _) >>= _)
  rw [bind_map_left]
  refine (t.2.serve (Rel := fun l z => z = (r.shared.1, applied bad i l r.shared.2) ∧ z.2.heads = l.map (Act.head rounds)) (fun y l z m e => ?_)
    (s := []) (s' := r.shared) ⟨rfl, h⟩).bind fun ⟨ρ, l⟩ ⟨ρ', z⟩ ⟨⟨e, nk⟩, e', hd⟩ => ?_
  · obtain ⟨rfl, hd⟩ := e
    rcases y with (y | _) | y
    · exact .ask y fun _ => .ret ⟨rfl, trivial, rfl, hd⟩
    · cases m
    · cases y <;> cases m
      all_goals exact .ret ⟨rfl, trivial, by simp only [applied, List.foldl_append]; rfl, by rw [List.map_append, ← hd]; rfl⟩
  · cases (e : ρ = ρ'); cases (e' : z = _)
    rw [serve_seq, serve_pass, one_heads]
    exact .ret ⟨hd, _, _, nk, rfl⟩
structure Pace (bad : ℕ → Prop) (i n : ℕ) (o : Order) (x : Slot → Command τ ⊕ In) (Go : Prop) (r₀ : Config (scheme Q)) (A : List Slot)
    (l : List (Slot × Act rounds Val F)) (r : Config (scheme Q)) : Prop where
  corrupt : r.log.Corrupt = bad
  started : ∀ j k c, r.log.Started j k c ↔ r₀.log.Started j k c ∨ ∃ a ∈ A, j = i ∧ k = run n a ∧ x a = .inl c
  keys : ∀ j k y, r.log.Noted j k (.key y) ↔ r₀.log.Noted j k (.key y)
  others : ∀ j, j ≠ i → r.state j = r₀.state j
  got : (r.state i).got = (r₀.state i).got
  stored : (r.state i).stored = (r₀.state i).stored
  loaded : (r.state i).loaded = (r₀.state i).loaded
  runs : ∀ k, (∀ a ∈ A, k ≠ run n a) → (r.state i).runs k = (r₀.state i).runs k
  ahead : Go → ∀ a ∈ A, Ahead o a ((r.state i).runs (run n a)) ∧ ((r.state i).runs (run n a) ≠ none → ∃ e ∈ sends l, e.1 = a)
  stop : ¬ Go → l = [] ∧ r.state i = r₀.state i
  spent : ∀ y, y ∈ (r.state i).spent ↔ y ∈ (r₀.state i).spent ∨ ∃ e ∈ sends l, y = (o.sid, e.1)
  prep : r.shared.1 = r₀.shared.1
  heads : r.shared.2.heads = []
  rest : r.shared.2.vowed = r₀.shared.2.vowed ∧ r.shared.2.counted = r₀.shared.2.counted ∧ r.shared.2.used = r₀.shared.2.used ∧
    r.shared.2.offer = r₀.shared.2.offer ∧ r.shared.2.leave = r₀.shared.2.leave
  sent : ∀ p j, r.shared.2.sent p j = r₀.shared.2.sent p j ∨ r₀.shared.2.sent p j = none ∧ j = i ∧ ∃ e ∈ sends l, p = e.2.1.at
  each : ∀ e ∈ sends l, e.1 ∈ A ∧ ∃ b, (r₀.state i).loaded o.sid = some b ∧ e.2.1 = (place o b e.1).1 ∧
    (rounds.Member i (place o b e.1) → r.shared.2.sent (place o b e.1) i = some e.2.2) ∧ (o.view ≠ [] → (r₀.state i).runs (run n e.1) ≠ none)
variable {x : Slot → Command τ ⊕ In} {A : List Slot} {l : List (Slot × Act rounds Val F)}
theorem Pace.start (c : r.log.Corrupt = bad) (h : r.shared.2.heads = []) : Pace bad i n o x Go r [] [] r :=
  ⟨c, by simp, fun _ _ _ => .rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => nofun, fun _ => ⟨rfl, rfl⟩, by simp [sends], rfl, h,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => .inl rfl, nofun⟩
theorem sends_append {V D} (l l' : List (Slot × Act rounds V D)) : sends (l ++ l') = sends l ++ sends l' := List.filterMap_append
theorem place_inj {b b' a a'} (e : place o b a = place o b' a') : a = a' := by
  have := congrArg (·.1.attempt) e; simpa [place, Round.single, Place.at] using this
theorem put_eq {p p' : rounds.At} {f : rounds.At → ℕ → Option Val} {v j} : put f p i v p' j = if p' = p ∧ j = i then some v else f p' j := by
  unfold put
  by_cases e : p' = p
  · subst e; rw [@update_self _ _ (_)]
    by_cases e : j = i
    · subst e; rw [@update_self _ _ (_), if_pos ⟨rfl, rfl⟩]
    · rw [@update_of_ne _ _ (_) _ _ e, if_neg fun c => e c.2]
  · rw [@update_of_ne _ _ (_) _ _ e, if_neg fun c => e c.1]
theorem Pace.step (P : Pace bad i n o x Go r₀ A l r) (new : a ∉ A) {ρ : Acts × Machine} (T : Turn Go (run n a) o a (r.state i) ρ) {out notes}
    (nk : ∀ y, .key y ∉ notes) (fresh : ∀ b, (r₀.state i).loaded o.sid = some b → (o.view ≠ [] → (r₀.state i).runs (run n a) ≠ none) →
      r₀.shared.2.sent (place o b a) i = none) :
    Pace bad i n o x Go r₀ (A ++ [a]) (l ++ ρ.1.map (a, ·)) ⟨r.log.add (.step i (run n a) (x a) out notes), update r.state i ρ.2, r.shared.1,
      { applied bad i ρ.1 r.shared.2 with heads := [] }⟩ := by
  have ne (a') (h : a' ∈ A) : run n a' ≠ run n a := fun e => new (Option.some.inj (run_inj e).2 ▸ h)
  have was : (r.state i).runs (run n a) = (r₀.state i).runs (run n a) := P.runs _ fun a' h => (ne a' h).symm
  have base : (∀ e ∈ sends l, e ∈ sends (l ++ ρ.1.map (a, ·))) := fun e h => sends_append .. ▸ List.mem_append_left _ h
  suffices h : let B := applied bad i ρ.1 r.shared.2; let l' := sends (l ++ ρ.1.map (a, ·))
      (Go → ρ.2.runs (run n a) ≠ none → ∃ e ∈ l', e.1 = a) ∧ (∀ y, y ∈ ρ.2.spent ↔ y ∈ (r₀.state i).spent ∨ ∃ e ∈ l', y = (o.sid, e.1)) ∧
      (B.vowed = r₀.shared.2.vowed ∧ B.counted = r₀.shared.2.counted ∧ B.used = r₀.shared.2.used ∧ B.offer = r₀.shared.2.offer ∧
        B.leave = r₀.shared.2.leave) ∧
      (∀ p j, B.sent p j = r₀.shared.2.sent p j ∨ r₀.shared.2.sent p j = none ∧ j = i ∧ ∃ e ∈ l', p = e.2.1.at) ∧
      ∀ e ∈ l', e.1 ∈ A ++ [a] ∧ ∃ b, (r₀.state i).loaded o.sid = some b ∧ e.2.1 = (place o b e.1).1 ∧ (rounds.Member i (place o b e.1) →
        B.sent (place o b e.1) i = some e.2.2) ∧ (o.view ≠ [] → (r₀.state i).runs (run n e.1) ≠ none) from ⟨corrupt_add.trans P.corrupt, fun j k c => by
      simp only [started_add, P.started, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc],
    fun j k y => noted_add.trans ((or_iff_left fun e => nk y e.2.2).trans (P.keys j k y)), fun j e => (update_of_ne e ..).trans (P.others j e),
    by simp only [update_self, T.got, P.got], by simp only [update_self, T.stored, P.stored], by simp only [update_self, T.loaded, P.loaded],
    fun k e => by
      simp only [update_self]
      exact (T.runs k (e a (by simp))).trans (P.runs k fun a' h => e a' (List.mem_append_left _ h)),
    fun g a' m => by
      simp only [update_self]
      rcases List.mem_append.1 m with m | m
      · rw [T.runs _ (ne a' m)]; exact (P.ahead g a' m).imp_right fun f e => (f e).imp fun _ f => ⟨base _ f.1, f.2⟩
      · cases List.mem_singleton.1 m; exact ⟨T.go g, h.1 g⟩,
    fun g => by simp only [update_self, T.stop g, P.stop g, List.map_nil, List.append_nil, and_self],
    by simp only [update_self]; exact h.2.1, P.prep, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  dsimp only
  rcases T.acts with ⟨e, sp, dead⟩ | ⟨b, v, pre, ld, e, hp, sp, lv⟩
  · simp only [e, sp, List.map_nil, List.append_nil]
    exact ⟨fun g c => (c (dead g)).elim, P.spent, P.rest, P.sent, fun e h => (P.each e h).imp_left (List.mem_append_left _)⟩
  have ss : sends (l ++ ρ.1.map (a, ·)) = sends l ++ [(a, (place o b a).1, v)] := by
    rw [sends_append, e]; rcases hp with rfl | ⟨q, rfl⟩ <;> rfl
  have ld₀ : (r₀.state i).loaded o.sid = some b := P.loaded ▸ ld
  have free : r.shared.2.sent (place o b a) i = none := (P.sent _ _).elim (·.trans (fresh b ld₀ (was ▸ lv))) fun ⟨_, _, e', m, c⟩ => by
    obtain ⟨m', b', -, c', -⟩ := P.each e' m
    exact (new (place_inj (b' := b') (c.trans (congrArg Place.at c')) ▸ m')).elim
  have bd : (applied bad i ρ.1 r.shared.2).sent = (if rounds.Member i (place o b a) then put r.shared.2.sent (place o b a) i v else r.shared.2.sent) ∧
      let B := applied bad i ρ.1 r.shared.2; B.vowed = r.shared.2.vowed ∧ B.counted = r.shared.2.counted ∧ B.used = r.shared.2.used ∧
        B.offer = r.shared.2.offer ∧ B.leave = r.shared.2.leave := by
    rw [e]; rcases hp with rfl | ⟨q, rfl⟩ <;> exact ⟨by simp [applied, Board.act, free], rfl, rfl, rfl, rfl, rfl⟩
  have keep (p j) (h : ¬ (p = place o b a ∧ j = i)) : (applied bad i ρ.1 r.shared.2).sent p j = r.shared.2.sent p j := by
    rw [bd.1]; split_ifs; exacts [put_eq.trans (if_neg h), rfl]
  rw [ss, sp]
  refine ⟨fun _ _ => ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩, fun y => by simp [P.spent, or_and_right, exists_or, or_comm, or_left_comm],
    ⟨bd.2.1.trans P.rest.1, bd.2.2.1.trans P.rest.2.1, bd.2.2.2.1.trans P.rest.2.2.1, bd.2.2.2.2.1.trans P.rest.2.2.2.1,
      bd.2.2.2.2.2.trans P.rest.2.2.2.2⟩, fun p j => ?_, fun e' m => ?_⟩
  · by_cases c : p = place o b a ∧ j = i
    · obtain ⟨rfl, rfl⟩ := c
      exact .inr ⟨fresh b ld₀ (was ▸ lv), rfl, _, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · exact (keep p j c).symm ▸ (P.sent p j).imp_right fun ⟨s, t, e', m, c⟩ => ⟨s, t, e', List.mem_append_left _ m, c⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨m', b', s, t, u, w⟩ := P.each e' m
      exact ⟨List.mem_append_left _ m', b', s, t, fun c => (keep _ _ fun c => new (place_inj c.1 ▸ m')).trans (u c), w⟩
    · cases List.mem_singleton.1 m
      exact ⟨by simp, b, ld₀, rfl, fun c => by show (applied ..).sent _ _ = _; rw [bd.1, if_pos c, put_eq, if_pos ⟨rfl, rfl⟩], was ▸ lv⟩
/-- The attempts run with their acts caught, or in the game with single attempts. -/
theorem pace (todo : List Slot) (P : Pace bad i n o x Go r₀ A l r) (nd : (A ++ todo).Nodup) (hon : ¬ bad i)
    (cap : (attempts fun c => (∃ a ∈ A ++ todo, x a = .inl c) ∨ ∃ i n, r₀.log.Started i n c).encard ≤ Q.attempts)
    (once : ∀ a ∈ todo, (x a).isLeft → ∀ c, ¬ r₀.log.Started i (run n a) c)
    (fresh : ∀ a ∈ todo, ∀ b, (r₀.state i).loaded o.sid = some b → (o.view ≠ [] → (r₀.state i).runs (run n a) ≠ none) →
      r₀.shared.2.sent (place o b a) i = none)
    (turn : ∀ a ∈ todo, ∀ m : Machine, m.loaded = (r₀.state i).loaded → m.runs (run n a) = (r₀.state i).runs (run n a) →
      ((o.sid, a) ∈ m.spent ↔ (o.sid, a) ∈ (r₀.state i).spent) →
      Leaves (Turn Go (run n a) o a m) (caught (m.step i (run n a) (x a))) ∧ Twin Mild (fun _ _ => True) NoKey (m.step i (run n a) (x a)) (m.step i (run n a) (x a))) :
    Sim (fun ρ ρ' => ρ'.1.1 = ρ.1.map (Prod.map id (Act.head rounds)) ∧ ρ.2 = ρ'.2.state i ∧ Pace bad i n o x Go r₀ (A ++ todo) (l ++ ρ.1) ρ'.2)
      (turns (fun a m => caught (m.step i (run n a) (x a))) todo (r.state i))
      ((turns (fun a _ => (fun r => (r.2, ())) <$> pushed i (run n a) (x a)) todo ()).serve (model Q).answer r) := by
  induction todo generalizing A l r with
  | nil => exact .ret ⟨rfl, rfl, by simpa using P⟩
  | cons a todo ih =>
    have new : a ∉ A := fun h => (List.disjoint_of_nodup_append nd) h List.mem_cons_self
    have ne (a') (h : a' ∈ A) : run n a ≠ run n a' := fun e => new (Option.some.inj (run_inj e).2 ▸ h)
    rw [turns, turns, serve_seq, Common.serve_map, bind_map_left]
    refine (push_one P.corrupt ⟨P.corrupt ▸ hon, le_trans (Set.encard_le_encard ?_) cap, fun e c s => ?_⟩ P.heads
      (turn a List.mem_cons_self _ P.loaded (P.runs _ ne) ((P.spent _).trans (or_iff_left ?_)))).bind fun ρ ρ' ⟨T, hd, out, notes, nk, e⟩ => ?_
    · rintro _ ⟨h, S, msg, e | ⟨j, k, e⟩⟩
      · exact ⟨h, S, msg, .inl ⟨a, by simp, e⟩⟩
      · exact ⟨h, S, msg, ((P.started ..).1 e).symm.imp (fun ⟨a', m, _, _, e⟩ => ⟨a', List.mem_append_left _ m, e⟩) fun e => ⟨j, k, e⟩⟩
    · exact ((P.started ..).1 s).elim (once a List.mem_cons_self e c) fun ⟨a', m, _, e, _⟩ => ne a' m e
    · rintro ⟨e, m, c⟩; cases (Prod.mk.inj c).2; exact new (P.each e m).1
    have P' := P.step new T (out := out) nk (fresh a List.mem_cons_self)
    rw [← e] at P'
    have := ih P' (by simpa using nd) (by simpa using cap) (fun a h => once a (List.mem_cons_of_mem _ h)) (fun a h => fresh a (List.mem_cons_of_mem _ h))
      fun a h => turn a (List.mem_cons_of_mem _ h)
    rw [show ρ'.2.state i = ρ.2 by rw [e]; exact update_self ..] at this
    rw [serve_seq]
    exact this.bind fun z z' ⟨a₁, a₂, a₃⟩ => .ret ⟨by simp [hd, a₁], a₂, by simpa using a₃⟩
end Block.Requests
