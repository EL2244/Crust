import Refine.MoulinMajorityFull.Proof.CoordinatorBase
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Wt
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables) (a : ByteBlame.CorruptReply G)

def rep : (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) → Two ByteMove.Reply (Asks G) x
  | .inl (.ora z) => X.ora z | .inl (.fn f) => X.call f
  | .inl (.committee ..) | .inl (.outside ..) | .inl (.start ..) | .inl (.reply ..) | .inl (.abort _) | .inl (.sign ..) | .inl (.hedge ..) => none
  | .inl (.refused ..) => default
  | .inr none => (0 : ℕ) | .inr (some _) => a
def ans (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) (s : Unit) : PMF (Two ByteMove.Reply (Asks G) x × Unit) := PMF.pure (rep X a x, s)
theorem ans_at : AtTables X (ans X a) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def note (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) (log : List Point) : List Point :=
  match x with | .inl (.ora z) => .inl z :: log | .inl (.fn f) => .inr f :: log | _ => log
inductive Holds (P : α → List Point → Prop) : List Point → Play G α → Prop
  | ret {log y} : P y log → Holds P log (.ret y)
  | ask {log x k} : Holds P (note x log) (k (rep X a x)) → Holds P log (.ask x k)
  | draw {log} {δ : Type} {d : PMF δ} {k} : (∀ r, Holds P log (k r)) → Holds P log (.draw d k)
variable {X a} {P : α → List Point → Prop} {Q : β → List Point → Prop} {log : List Point}
theorem Holds.bind {p : Play G α} {f : α → Play G β} (h : Holds X a P log p) (u : ∀ y l, P y l → Holds X a Q l (f y)) :
    Holds X a Q log (p.bind f) := by
  induction h with
  | ret h => exact u _ _ h
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih
theorem Holds.mono {P' : α → List Point → Prop} {p : Play G α} (h : Holds X a P log p) (u : ∀ y l, P y l → P' y l) : Holds X a P' log p := by
  induction h with
  | ret h => exact .ret (u _ _ h)
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih
theorem Holds.and {P' : α → List Point → Prop} {p : Play G α} (h : Holds X a P log p) (h' : Holds X a P' log p) :
    Holds X a (fun y l => P y l ∧ P' y l) log p := by
  induction h with
  | ret h => cases h' with | ret h' => exact .ret ⟨h, h'⟩
  | ask _ ih => cases h' with | ask h' => exact .ask (ih h')
  | draw _ ih => cases h' with | draw h' => exact .draw fun r => ih r (h' r)
theorem holds_any (p : Play G α) : ∀ log, Holds X a (fun _ _ => True) log p := by
  induction p with
  | ret y => exact fun _ => .ret trivial
  | draw d k ih => exact fun l => .draw fun r => ih r l
  | ask x k ih => exact fun l => .ask (ih _ _)
theorem Holds.logged {p : Play G α} (h : Holds X a P log p) : ∀ e ∈ (distOn (ans X a) (Coordinator.logged p log) ()).support, P e.1.1 e.1.2 := by
  induction h with
  | ret h => intro e m; rw [Coordinator.logged, distOn, PMF.mem_support_pure_iff] at m; rw [m]; exact h
  | @ask l x k _ ih =>
    intro e m
    rw [Coordinator.logged, distOn, ans, PMF.pure_bind] at m
    refine ih e ?_
    rcases x with y | _ | y
    · cases y <;> exact m
    all_goals exact m
  | draw _ ih =>
    intro e m
    rw [Coordinator.logged, distOn, PMF.mem_support_bind_iff] at m
    obtain ⟨r, -, m⟩ := m
    exact ih r e m
theorem Holds.dist {p : Play G α} {R : α → Prop} (h : Holds X a (fun y _ => R y) log p) : ∀ e ∈ (distOn (ans X a) p ()).support, R e.1 := by
  generalize e : (fun y (_ : List Point) => R y) = P at h
  induction h with
  | ret h => intro e' m; rw [distOn, PMF.mem_support_pure_iff] at m; rw [m]; subst e; exact h
  | ask _ ih => intro e' m; rw [distOn, ans, PMF.pure_bind] at m; exact ih e' m
  | draw _ ih =>
    intro e' m
    rw [distOn, PMF.mem_support_bind_iff] at m
    obtain ⟨r, -, m⟩ := m
    exact ih r e' m
theorem Holds.some {p : Play G α} (h : Holds X a P log p) : ∃ y l, log ⊆ l ∧ P y l := by
  induction h with
  | ret h => exact ⟨_, _, List.Subset.refl _, h⟩
  | @ask l x k _ ih =>
    obtain ⟨y, l', s, h⟩ := ih
    refine ⟨y, l', List.Subset.trans ?_ s, h⟩
    unfold note; split <;> first | exact List.subset_cons_self _ _ | exact List.Subset.refl _
  | @draw _ _ d _ _ ih => exact ih d.support_nonempty.some
theorem Holds.tracks {Halts : List Point → Prop} {F F' R : α → Prop} (mono : ∀ l l', l ⊆ l' → Halts l → Halts l')
    (hP : ∀ y l, P y l → R y ∧ ¬ F y ∧ ¬ Halts l) {p q : Play G α} (t : Tracks X Halts F F' Eq log p q) :
    Holds X a P log p → ∀ log', Holds X a (fun y _ => R y ∨ F' y) log' q := by
  induction t with
  | halts h => intro u; obtain ⟨y, l, s, v⟩ := u.some; exact ((hP _ _ v).2.2 (mono _ _ s h)).elim
  | free h => intro u; cases u with | ret u => exact ((hP _ _ u).2.1 h).elim
  | free' h => exact fun _ _ => .ret (.inr h)
  | ret h => intro u _; cases u with | ret u => exact .ret (.inl (h ▸ (hP _ _ u).1))
  | ora _ ih => intro u; cases u with | ask u => exact ih u
  | fn _ ih => intro u; cases u with | ask u => exact ih u
  | ora' _ ih => exact fun u l => .ask (ih u _)
  | fn' _ ih => exact fun u l => .ask (ih u _)
  | @ask l x k k' h _ ih =>
    intro u l'
    cases u with | ask u =>
    have : note x l = l := by
      rcases x with y | y
      · cases y <;> first | rfl | cases h _ rfl
      · rfl
    exact .ask (ih _ (this ▸ u) _)
  | draw _ ih => intro u l; cases u with | draw u => exact .draw fun r => ih r (u r) l

variable (X a) in
def Goes (log : List Point) (p : Host G α) (P : Except Quit α → List Point → Prop) : Prop := ∀ s, Holds X a (fun x l => P x.1 l) log (p.run s)
abbrev Gives (P : α → List Point → Prop) (x : Except Quit α) (l : List Point) : Prop := ∃ y, x = .ok y ∧ P y l
variable {E : Except Quit β → List Point → Prop}
theorem goes_pure {y : β} (h : E (.ok y) log) : Goes X a log (pure y) E := fun _ => .ret h
theorem goes_throw {q} (h : E (.error q) log) : Goes X a log (throw q : Host G β) E := fun _ => .ret h
theorem Goes.bind {p : Host G α} {f : α → Host G β} (h : Goes X a log p (Gives P)) (u : ∀ y l, P y l → Goes X a l (f y) E) :
    Goes X a log (p >>= f) E := fun s => (h s).bind (by rintro ⟨_, s'⟩ l ⟨y, rfl, v⟩; exact u y l v s')
theorem goes_game {p : ByteBlame.Coordinator G α} (h : ∀ s, Holds X a (fun x l => P x.1 l) log (p s)) : Goes X a log (game p) (Gives P) :=
  fun s => (h s).bind fun y _ v => .ret ⟨y.1, rfl, v⟩
theorem goes_hear (v) : Goes X a log (game (ByteBlame.askCorrupt v)) (Gives fun y l => y = a ∧ l = log) := goes_game fun _ => .ask (.ret ⟨rfl, rfl⟩)
theorem Holds.run {p : Orc α} {f : α → Play G β} {l y} (h : Runs X p l y) (u : Holds X a Q (l ++ log) (f y)) :
    Holds X a Q log ((Orc.play p).bind f) := by
  induction h generalizing log with
  | ret y => exact u
  | draw _ ih => exact ih u
  | @ask z k l y _ ih =>
    rw [List.append_assoc] at u
    cases z <;> exact .ask (ih u)
theorem goes_call {p : Mo α} {f : α → Host G β} {l y} (h : Runs X p.run l (some y)) (u : Goes X a (l ++ log) (f y) E) :
    Goes X a log (ofModel p >>= f) E := fun s => by rw [ofModel_bind]; exact Holds.run h (u s)

variable (X a) in
structure Safe (p : Host G α) : Prop where (goes : ∀ log, Goes X a log p fun x _ => x ≠ .error .other)
theorem safe_pure (y : α) : Safe X a (pure y) := ⟨fun _ => goes_pure nofun⟩
theorem safe_off : Safe X a (throw Quit.off : Host G α) := ⟨fun _ => goes_throw nofun⟩
theorem safe_broke : Safe X a (throw Quit.broke : Host G α) := ⟨fun _ => goes_throw nofun⟩
theorem Safe.bind {p : Host G α} {f : α → Host G β} (h : Safe X a p) (u : ∀ y, Safe X a (f y)) : Safe X a (p >>= f) := ⟨fun l s =>
  (h.goes l s).bind (by
    rintro ⟨x | x, s'⟩ l' v
    · exact .ret fun e => v (by cases e; rfl)
    · exact (u x).goes l' s')⟩
theorem Safe.map {p : Host G α} (f : α → β) (h : Safe X a p) : Safe X a (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => safe_pure _
theorem safe_game (p : ByteBlame.Coordinator G α) : Safe X a (game p) := ⟨fun l s => (holds_any (p s) l).bind fun _ _ _ => .ret nofun⟩
theorem safe_result (r : Aeneas.Std.Result α) : Safe X a (ofResult r) := by
  unfold ofResult; cases returned r; exacts [safe_broke, safe_pure _]
theorem safe_ite {c : Prop} [Decidable c] {p q : Host G α} (h : Safe X a p) (u : Safe X a q) : Safe X a (if c then p else q) := by
  split; exacts [h, u]
variable {S O : Type} {t : MoulinMajority.Task G} {i : Party G}
theorem safe_feed (call : S → ℕ → Bytes → Aeneas.Std.Result (α × S)) : ∀ l s, Safe X a (feed ofResult call l s)
  | [], _ => safe_pure _
  | (_, _) :: l, _ => (safe_result _).bind fun _ => (safe_feed call l _).bind fun _ => safe_pure _
theorem safe_words (v o x) : Safe X a (words t i v o x) := (safe_game _).bind fun _ => safe_ite safe_off (safe_pure _)
theorem safe_ended (C : Calls Aeneas.Std.Result S O) (s c) : Safe X a (ended ofResult t i C s c) := by
  unfold ended
  refine (safe_result _).bind fun b => ?_
  cases b
  · simpa using (safe_result _).map _
  · simp only [if_true, LawfulMonad.bind_assoc]
    exact (safe_words ..).bind fun _ => ((safe_feed ..).map _).bind fun _ => (safe_result _).map _
theorem safe_onward (C : Calls Aeneas.Std.Result S O) {next} (h : ∀ s v p, Safe X a (next s v p)) (y s c p) :
    Safe X a (onward ofResult t i C next y s c p) := by
  unfold onward
  split
  · refine (safe_result _).bind fun ⟨o, s⟩ => ?_
    rcases o with _ | _ | o
    exacts [safe_broke, safe_ite (h ..) safe_broke, safe_ite (safe_pure _) (safe_ite (safe_pure _) safe_broke)]
  · exact (safe_ended ..).map _
theorem safe_rounds (C : Calls Aeneas.Std.Result S O) : ∀ n s v x o c p, Safe X a (rounds ofResult t i C n s v x o c p)
  | 0, _, _, _, _, _, _ => safe_broke
  | n + 1, _, _, _, _, _, _ => (safe_result _).bind fun _ => (safe_words ..).bind fun _ => safe_ite safe_broke <|
      (safe_feed ..).bind fun _ => (safe_feed ..).bind fun _ => safe_onward C (fun _ _ _ => safe_rounds C n ..) ..
variable (C : Code G Aeneas.Std.Result)
theorem safe_closing (r v c) : Safe X a (closing ofResult t i C r v c) :=
  (safe_words ..).bind fun _ => (safe_feed ..).bind fun _ => safe_ite safe_broke (safe_pure _)
theorem safe_phases (c) : ∀ n r b, Safe X a (signingSessions ofResult t i C c n r b)
  | 0, _, _ => safe_pure _
  | n + 1, r, b => by
    unfold signingSessions
    refine (safe_game _).bind fun y => ?_
    split
    swap; · exact safe_pure _
    refine (safe_result _).bind fun _ => safe_ite safe_off ((safe_result _).bind fun y => ?_)
    split
    swap; · exact safe_broke
    refine (safe_rounds ..).bind fun y => ?_
    split
    split
    swap; · exact safe_pure _
    refine Safe.bind ?_ fun _ => safe_ite (safe_pure _) ((safe_game _).bind fun _ => safe_phases c n ..)
    cases ‹Option (ByteBlame.View G)›; exacts [safe_pure _, safe_closing ..]
theorem safe_batch (b files S K n) : Safe X a (batch ofResult i C b files S K n) := by
  unfold batch
  refine safe_ite safe_off ((safe_game _).bind fun _ => (safe_game _).bind fun _ => (safe_result _).bind fun y => ?_)
  split
  swap; · exact safe_broke
  refine (safe_rounds ..).bind fun ⟨y, c, p⟩ => Safe.bind ?_ fun _ => ?_
  · unfold beyond
    split
    exacts [safe_pure _, safe_broke, (safe_closing ..).bind fun _ => safe_ite (safe_pure _) (safe_phases ..)]
  · dsimp only
    exact safe_ite ((safe_pure _).bind fun _ => safe_pure _) (((safe_game _).map _).bind fun _ => safe_pure _)
end Refine.MoulinMajorityFull.Coordinator.Wt
