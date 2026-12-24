import Moulin.UCall
import Model.SK.Eff
/-! What stays along a step, in the model, the game and the shadow. -/
namespace Threshold.Moulin.Log
open Skel E2E E2E.RO Fields MM Spec Classical Ty
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {w w' : World Lang.Store} {s : Shadow} {t t' : RWorld K} {b b' : BK} {L : Lim} {U : Setup}

def Mute {J : Kem1} : RCmd J → Prop | .hash _ | .ro _ | .ek _ | .setEk .. | .okRun .. | .task .. | .copy _ | .hear .. => True | _ => False
theorem all_ite {Q A α : Type} {p : α → Prop} {c : Prop} [Decidable c] {x y : Prog Q A α} (h1 : SK.All p x) (h2 : SK.All p y) :
    SK.All p (if c then x else y) := by split <;> assumption
theorem mute_log {J : Kem1} {t : RWorld J} {q : RCmd J} (hq : Mute q) (cap np) : SK.All (fun r => r.2.log = t.log) (rctrl U cap E np false t q) := by
  have hel : ∀ (z : RWorld J) p hd name per seed, z.log = t.log → SK.All (fun r => r.2.log = t.log) (rhello U z p hd name per seed) :=
    fun z p hd name per seed e => by
      unfold rhello
      exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ =>
        SK.All.bind' _ fun _ => e
  cases q with
  | hash | ro | ek | hear => exact SK.All.bind' _ fun _ => rfl
  | okRun => exact rfl
  | setEk => exact (apply_ite RWorld.log ..).trans (ite_self _)
  | copy =>
    simp only [rctrl, rstep, RWorld.wake]
    split
    · exact all_ite (SK.All.fail _) rfl
    · exact rfl
  | task =>
    refine all_ite rfl (all_ite (SK.All.fail _) (all_ite (hel _ _ _ _ _ _ rfl) ?_))
    split
    · exact hel _ _ _ _ _ _ rfl
    · exact rfl
  | _ => exact hq.elim
def Stays (t t' : RWorld K) : Prop := ∀ (n : Nat) rp, t.procs[n]? = some rp →
  ∃ rp', t'.procs[n]? = some rp' ∧ rp'.hd = rp.hd ∧ rp'.i = rp.i ∧ ∀ rid, rp.rid = some rid → rp'.rid = some rid
theorem stays_of (h : t'.procs = t.procs) : Stays t t' := fun _ rp a => ⟨rp, h ▸ a, rfl, rfl, fun _ e => e⟩
theorem get_snoc {α : Type} {l : List α} {n : Nat} {x : α} (m : List α) (a : l[n]? = some x) : (l ++ m)[n]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
theorem stays_set {h : Nat} {P P' : RProc K} (a : t.procs[h]? = some P) (f : SK.L.Fix P P') (r : ∀ y, P.rid = some y → P'.rid = some y)
    (e : t'.procs = t.procs.set h P') : Stays t t' := fun n rp c => by
  rw [e]
  by_cases z : h = n
  · subst z
    cases a.symm.trans c
    exact ⟨P', List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1, f.2.1, f.2.2.2.1, r⟩
  · exact ⟨rp, (List.getElem?_set_ne z).trans c, rfl, rfl, fun _ e => e⟩
theorem eff_stays {q : RCmd K} (h : SK.L.Eff U false q t t') : Stays t t' := by
  cases h with
  | same a => exact stays_of a
  | approve _ _ _ _ a => exact stays_of a
  | put _ _ _ a c e => exact stays_set a c.fix (fun _ y => c.rid.trans y) e
  | task _ _ _ _ _ _ _ _ _ _ e => exact fun _ rp c => ⟨rp, e ▸ get_snoc _ c, rfl, rfl, fun _ e => e⟩
  | copy _ _ _ _ e => exact fun _ rp c => ⟨rp, e ▸ get_snoc _ c, rfl, rfl, fun _ e => e⟩
  | first _ _ _ _ _ _ _ a n f _ _ _ _ e => exact stays_set a f (fun _ y => nomatch n.symm.trans y) e
  | emit _ _ _ _ _ _ _ a _ f r _ _ _ _ _ e => exact stays_set a f (fun _ y => r.trans y) e
  | fail _ _ _ _ _ a _ c _ _ _ e => exact stays_set a c.fix (fun _ y => c.rid.trans y) e
  | begin _ _ _ _ _ _ _ _ _ _ a _ f r _ _ _ _ _ _ _ _ _ _ e => exact stays_set a f (fun _ y => r.trans y) e
theorem play_stays {α : Type} {T : RC α} {a} (g : Gives Ω (playR codec L U E T t b) ((a, t'), b')) : Stays t t' := by
  induction T generalizing t b with
  | ret x => cases g; exact stays_of rfl
  | coin d k ih => exact g.elim
  | ask c k ih =>
    obtain ⟨a, t₁, b₁, g1, g2⟩ := play_ask g
    have x := eff_stays (all_gives (SK.L.rctrl_all U L.cap E L.n false t c) g1)
    intro n rp h
    obtain ⟨y, y1, y2, y3, y4⟩ := x n rp (by cases c <;> exact h)
    obtain ⟨z, z1, z2, z3, z4⟩ := ih a g2 n y y1
    exact ⟨z, z1, z2.trans y2, z3.trans y3, fun _ e => z4 _ (y4 _ e)⟩
theorem play_mute {α : Type} {T : RC α} (h : Asks Mute T) {a} (g : Gives Ω (playR codec L U E T t b) ((a, t'), b')) : t'.log = t.log := by
  induction T generalizing t b with
  | ret x => cases g; rfl
  | coin d k ih => exact g.elim
  | ask c k ih =>
    obtain ⟨a, t₁, b₁, g1, g2⟩ := play_ask g
    exact (ih a (h.2 a) g2).trans (all_gives (mute_log h.1 _ _) g1)
theorem mute_askR (p : XQ) : Asks Mute (askR E pad p) := by
  unfold askR
  cases Orc.answer id E pad p with
  | inl y => trivial
  | inr z =>
    simp only [Sum.elim_inr]
    split
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩
    · exact fun b => b.elim
theorem mute_seen {α β : Type} (T : Orc α) (f : α → β) : Asks Mute ((onto (askR E pad) T).map f) :=
  asks_bind (Blk.asks_onto _ mute_askR T) fun _ => trivial
theorem mute_give : ∀ {l : List (RCmd K)}, (∀ c ∈ l, Mute c) → Asks Mute (give l)
  | [], _ => trivial
  | [c], h => ⟨h c List.mem_cons_self, fun _ => trivial⟩
  | c :: _ :: _, h => ⟨h c List.mem_cons_self, fun _ => mute_give fun x m => h x (List.mem_cons_of_mem _ m)⟩
theorem mute_red (c : Cmd XQ) (hc : ∀ n e inp msg, c ≠ .call n e inp msg) : Asks Mute (red code room W U E pad s c) := by
  cases c with
  | xof p => exact asks_bind (mute_askR p) fun _ => trivial
  | make p =>
    simp only [red]; split
    · exact ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | exact mute_seen ..⟩
    · trivial
  | claim p ek =>
    simp only [red]; split
    · exact asks_bind (mute_give fun c m => by split at m <;> simp at m; subst m; trivial) fun _ => trivial
    · trivial
  | start p e other x y inp coins =>
    simp only [red]; split
    · split
      · refine asks_bind ⟨trivial, fun a => by cases a <;> first | exact fun b => b.elim | trivial⟩ fun _ =>
          asks_bind (mute_give fun c m => ?_) fun _ => mute_seen ..
        obtain ⟨z, -, m⟩ := List.mem_flatMap.1 m
        rcases List.mem_append.1 m with m | m
        · split at m <;> simp at m; subst m; trivial
        · cases List.mem_singleton.1 m; trivial
      · trivial
    · trivial
  | call n e inp msg => exact absurd rfl (hc n e inp msg)
  | copy n kg =>
    simp only [red]; split
    · split
      · exact asks_bind (mute_give fun c m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial) fun _ => trivial
      · trivial
    · trivial
  | hear p inp =>
    simp only [red]; split
    · exact asks_bind (mute_give fun c m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial) fun _ => mute_seen ..
    · trivial

def Grown (w w' : World Lang.Store) : Prop := ∀ (h : Nat) Q, w.procs[h]? = some Q →
  ∃ Q', w'.procs[h]? = some Q' ∧ Q'.who = Q.who ∧ Q'.task = Q.task ∧ Q.calls <+: Q'.calls
theorem step_grown (c : Cmd XQ) {a : Threshold.Ans} (g : Gives Ω (stepP code W E pad w c) (a, w')) : Grown w w' := by
  suffices k : LazyTools.Rets (fun r => Grown w r.2) (stepP code W E pad w c) from rets_gives k g
  have id' : Grown w w := fun _ Q a => ⟨Q, a, rfl, rfl, List.prefix_refl _⟩
  cases c with
  | make p =>
    simp only [stepP]
    split
    · exact fun _ _ => LazyTools.rets_map _ fun _ => id'
    · exact id'
  | xof p => exact Blk.rets_onto _ (show LazyTools.Rets _ (step (codeMachine code) W w (.xof p)) from fun _ => id')
  | claim p ek =>
    refine Blk.rets_onto _ ?_
    simp only [step, LazyTools.Rets]
    split <;> exact id'
  | copy n kg =>
    exact Blk.rets_onto _ (show LazyTools.Rets _ (step (codeMachine code) W w (.copy n kg)) from
      fun _ Q a => ⟨Q, get_snoc _ a, rfl, rfl, List.prefix_refl _⟩)
  | start p e other y z inp coins =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · split
      · exact LazyTools.rets_map _ fun _ _ Q a => ⟨Q, get_snoc _ a, rfl, rfl, List.prefix_refl _⟩
      · exact id'
    · exact id'
  | call n e inp msg =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · next P hP =>
      split
      · refine LazyTools.rets_map _ fun _ h Q a => ?_
        by_cases z : n = h
        · subst z
          cases hP.symm.trans a
          refine ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1, ?_⟩
          split
          · exact ⟨rfl, rfl, List.prefix_append ..⟩
          · exact ⟨rfl, rfl, List.prefix_refl _⟩
        · exact ⟨Q, (List.getElem?_set_ne z).trans a, rfl, rfl, List.prefix_refl _⟩
      · exact id'
    · exact id'
  | hear p inp =>
    refine Blk.rets_onto _ ?_
    simp only [step]
    split
    · exact LazyTools.rets_map _ fun _ => id'
    · exact id'
end Threshold.Moulin.Log
