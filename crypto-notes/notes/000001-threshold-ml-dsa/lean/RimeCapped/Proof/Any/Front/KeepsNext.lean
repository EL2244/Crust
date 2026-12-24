import RimeCapped.Proof.Any.Front.Sane
import RimeCapped.Proof.Any.Front.Below
import RimeCapped.Proof.Basics
import Common.Tools.Encoding
/-! # Any T of N: the changes of state that a move of the middle game can make -/
noncomputable section
namespace RimeCapped.Any.Middle
open Classical Finset Function Common Row
open scoped ENNReal
variable {G : Sharing} {D : Draws G} {α β : Type}

/-- P holds of each value that p can give. -/
def Every (P : α → Prop) (p : PMF α) : Prop := ∀ r ∈ p.support, P r
namespace Every
variable {P : α → Prop}
theorem pure {v : α} (h : P v) : Every P (pure v) := fun _ hr => by rwa [(PMF.mem_support_pure_iff _ _).1 hr]
theorem bind {p : PMF β} {f : β → PMF α} (h : ∀ v ∈ p.support, Every P (f v)) : Every P (p >>= f) := fun r hr =>
  let ⟨v, m, c⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; h v m r c
theorem map {p : PMF β} {f : β → α} (h : Every (fun v => P (f v)) p) : Every P (f <$> p) := fun _ hr =>
  let ⟨v, c, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; e ▸ h v c
theorem elim {γ : Type} {o : Option γ} {p : PMF α} {f : γ → PMF α} (h : Every P p) (h' : ∀ v, o = some v → Every P (f v)) :
    Every P (o.elim p f) := by cases o; exacts [h, h' _ rfl]
theorem ite {c : Prop} {_ : Decidable c} {p p' : PMF α} (h : c → Every P p) (h' : Every P p') : Every P (if c then p else p') := by
  split; exacts [h ‹_›, h']
theorem each {n : ℕ} {p : Fin n → PMF α} {P : Fin n → α → Prop} (h : ∀ j, Every (P j) (p j)) :
    Every (fun v => ∀ j, P j (v j)) (each n p) := fun v hv j => h j _ fun e => by
  rw [PMF.mem_support_iff, each_apply] at hv
  exact hv (prod_eq_zero (mem_univ j) e)
end Every

/-- The states that a move m can lead to from t. -/
inductive Next (m : Move G) (t : St G) : St G → Prop
  | same : t.tested m = 0 → Next m t t
  | deal (v) : t.tested m = 0 → t.key = none → Next m t { t with key := some v }
  | name (g) : t.tested m = 0 → t.key.isSome → Next m t { t with gid := some g }
  | commit (i r) : m = .commit i → t.gid.isSome → i ∉ G.C.1 → Next m t (entered t i r)
  | lose (h u) : t.sessions[h]? = some u → (t.tested m = 0 ∨ t.tested m = 1 ∧ u.stage = 4) → Next m t (t.lose h u)
  | opened (h u S n list sums vw sd y J) : t.tested m = 0 → t.sessions[h]? = some u → u.stage = 1 → S.at n = u.i → list n = (u.cm, u.cm') →
      (t.books u.i).att + G.ρ.K ≤ G.ρ.Qa → (J = t.joined ∨ (t.Mates S u.i fun v => v.stage = 2 ∧ v.vw = vw) ∧
        ∃ seeds x keys, J = update t.joined vw (some ⟨S, list, sums, seeds, x, keys⟩)) →
      Next m t { t.put h (u.opened S list sums vw sd y (t.books u.i).next) with
        books := update t.books u.i (((t.books u.i).opened G.ρ.ns).drawn G.ρ.K), joined := J }
  | refined (h u sds es lows r v vw) : t.tested m = 0 → t.sessions[h]? = some u → u.stage = 2 → (∀ j, ∀ x ∈ r j, es j = some x.1) →
      Next m t (t.put h (u.refined sds es lows r v vw))
  | revealed (h u S msg mu live vw sd spare X) (τ : Party G → Tag) : t.tested m = 0 → t.sessions[h]? = some u → u.stage = 3 → u.S = some S → mu.length = 64 →
      (∀ j, (live j).isSome → (u.kept j).isSome) → (X = t.aims ∨ ((t.joined u.vw).isSome ∧ t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw) ∧
        ∃ seeds hit, X = update t.aims vw (some ⟨S, u.revealed mu live vw sd spare, seeds, hit⟩)) →
      Next m t { t.put h (u.revealed mu live vw sd spare) with
        approved := msg :: t.approved, aimed := mu :: t.aimed, aims := X
        tags := fun z => if z.1 = vw ∧ z.2.1 = u.i then some (τ z.2.2) else t.tags z }
  | flagged (h u S X r) : t.tested m ≤ 1 → t.sessions[h]? = some u → u.stage = 4 → t.aims u.last = some X →
      (∀ j, ∀ x ∈ r j, u.target X j = some x) → Next m t (flagged t h u S r)
  | answered (u j r z out) : t.tested m = 0 → u ∈ t.sessions → u.stage = 5 → u.ready j = some r → Next m t (answered t u j r.1 z out)

variable {a : Rho × Mat} {key : Key G} {t : St G} {T : Table D} {m : Move G}
theorem next_take {h n : ℕ} {step : Rec G → Dig → PMF (Done D β)} (h0 : t.sessions[h]? = none → t.tested m = 0)
    (h1 : ∀ u, t.sessions[h]? = some u → t.tested m = 0 ∨ t.tested m = 1 ∧ u.stage = 4)
    (H : ∀ u g, t.sessions[h]? = some u → u.stage = n → Every (fun r => ∀ v ∈ r.1, Next m t v.2) (step u g)) :
    Every (fun r => Next m t r.2.1) (take t T h n step) := by
  unfold take
  rcases e : t.sessions[h]? with _ | u
  · exact .pure (.same (h0 e))
  have no : Every (fun r : Done D β => ∀ v ∈ r.1, Next m t v.2) (pure (none, T)) := .pure nofun
  have : Every (fun r : Done D β => ∀ v ∈ r.1, Next m t v.2) (if u.stage = n ∧ n ≠ 0 then t.gid.elim (pure (none, T)) (step u) else pure (none, T)) :=
    .ite (fun c => .elim no fun g _ => H u g e c.1) no
  refine .map fun r hr => ?_
  obtain ⟨_ | v, S⟩ := r
  · exact .lose h u e (h1 u e)
  · exact this _ hr v rfl
theorem sets_offset {u : Rec G} {sds es lows} : ∀ c ∈ (run (sets (D := D) a t u sds es lows) T).support, ∀ j, ∀ x ∈ c.1 j, es j = some x.1 := by
  unfold sets
  rcases t.joined u.vw with _ | J
  · refine mem_run_each (P := fun j (v : Option (Fin G.ρ.J × Places G.ρ.m)) _ => ∀ x ∈ v, es j = some x.1) (fun _ _ _ _ _ c => c) fun j S _ r hr => ?_
    rcases e : es j with _ | e' <;> rw [e] at hr
    · rw [mem_run_pure.1 hr]; nofun
    · obtain ⟨k, -, hr⟩ := mem_lawWith_map.1 hr
      generalize places _ _ _ _ = o at hr
      subst hr
      intro x hx
      obtain ⟨I, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      rfl
  · intro c hc j x hx
    rw [mem_run_pure.1 hc] at hx
    obtain ⟨e, he, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨I, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact he
theorem outcome_offset (y : Pair) (c : Option (Fin G.ρ.J × Places G.ρ.m)) :
    Every (fun r => ∀ x ∈ r, c = some (x.1, x.2.1)) (outcome (D := D) a y c) := by
  rcases c with _ | c
  · exact .pure nofun
  · refine .map fun r _ x hx => ?_
    obtain ⟨I, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    rfl
theorem flag_target (x : Centre) (v : Option (Ready G.ρ × Bytes)) : Every (fun r => ∀ y ∈ r, v = some y) (flag (D := D) x v) := by
  rcases v with _ | v
  · exact .pure nofun
  · refine .map fun b _ y hy => ?_
    cases b
    · cases hy
    · exact hy

theorem next_answer (m : Move G) : Every (fun r => Next m t r.2.1) (answer D a key m (t, T)) := by
  have no {β : Type} {S : Table D} : Every (fun r : Done D β => ∀ v ∈ r.1, Next m t v.2) (pure (none, S)) := .pure nofun
  cases m with
  | hash | ask => exact .map fun _ _ => .same rfl
  | deal rest =>
    refine .pure ?_
    split
    · exact .same rfl
    · exact .deal _ rfl (by simpa using ‹¬ t.key.isSome›)
  | name g =>
    refine .pure ?_
    dsimp only
    split
    · exact .name _ rfl (And.left ‹_›)
    · exact .same rfl
  | commit i =>
    exact .ite (fun c => .map (.bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure (.commit i _ rfl c.1 c.2))) (.pure (.same rfl))
  | «open» h S list sums =>
    refine next_take (fun _ => rfl) (fun _ _ => .inl rfl) fun u g hu hs => .elim no fun n hn => .ite (fun c => ?_) no
    refine .bind fun r _ => .bind fun sd _ => .bind fun y _ => .bind fun keys _ => .pure ?_
    rintro _ ⟨⟩
    refine .opened h u S n list sums r.1 sd y _ rfl hu hs (place_eq_some.1 hn) c.1 c.2.1 ?_
    rcases e : joins t r.2 u g S list n r.1 sd with _ | o
    · exact .inl rfl
    · refine .inr ⟨?_, _, _, _, rfl⟩
      by_contra q
      simp [joins, q] at e
  | refine h sds es =>
    refine next_take (fun _ => rfl) (fun _ _ => .inl rfl) fun u g hu hs => .elim no fun S _ => .bind fun l _ => .elim no fun lows _ =>
      .ite (fun _ => .bind fun c hc => .bind fun r hr => .bind fun v _ => .bind fun w _ => .pure ?_) no
    rintro _ ⟨⟩
    exact .refined h u sds es lows r v w.1 rfl hu hs fun j x hx =>
      sets_offset c hc j (x.1, x.2.1) (Every.each (fun j => outcome_offset (u.y j) (c.1 j)) r hr j x hx)
  | reveal h msg live =>
    refine next_take (fun _ => rfl) (fun _ _ => .inl rfl) fun u g hu hs => .elim no fun S hS => .elim no fun n _ => .elim no fun k _ =>
      .ite (fun c => .bind fun d hd => .bind fun w _ => .bind fun sd _ => .bind fun r _ => .bind fun spare _ => .bind fun τ _ => .pure ?_) no
    rintro _ ⟨⟩
    have hmu : d.1.length = 64 := lawWith_leaves (P := fun mu : Bytes => mu.length = 64)
      (p := digest (Code.hash D) (.of a k) msg) (fun _ _ => length_take64 _) T d hd
    refine .revealed h u S msg d.1 live w.1 sd spare _ τ rfl hu hs hS hmu c ?_
    rcases e : completes t w.2 u g S n w.1 sd with _ | o
    · exact .inl rfl
    · refine .inr ⟨?_, _, _, rfl⟩
      by_contra q
      rw [completes, if_neg q] at e
      cases e
  | sign h sds tags =>
    have le : t.tested (.sign h sds tags) ≤ 1 := by simp only [St.tested]; split <;> omega
    refine next_take (fun e => by simp [St.tested, e]) (fun u e => ?_) fun u g hu hs => .elim no fun S _ => .bind fun l _ => .elim no fun X hX =>
      .bind fun r hr => .pure ?_
    · by_cases c : u.stage = 4 <;> simp [St.tested, e, c]
    rintro _ ⟨⟩
    exact .flagged h u S X r le hu hs (Option.filter_eq_some_iff.1 hX).1 (Every.each (fun j => flag_target _ (u.target X j)) r hr)
  | respond h j =>
    refine next_take (fun _ => rfl) (fun _ _ => .inl rfl) fun u g hu hs => .elim no fun S _ => .elim no fun r hr out ho => ?_
    have : ∃ x, out = (some (x, answered t u j r.1 (r.1.y.1 + scale r.1.c (key.answering u.i S)) x), T) := by
      revert out
      exact Every.ite (fun _ => .bind fun x _ => .pure ⟨x, rfl⟩) (.bind fun x _ => .pure ⟨x, rfl⟩)
    obtain ⟨x, rfl⟩ := this
    rintro _ ⟨⟩
    exact .answered u j r _ x rfl (List.mem_of_getElem? hu) hs (Option.filter_eq_some_iff.1 hr).1
  | expire h => exact .map (next_take (fun _ => rfl) (fun _ _ => .inl rfl) fun _ _ _ _ => no)
end RimeCapped.Any.Middle
