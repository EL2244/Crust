import Graupel.Moves.Quantum.Proof.KeyFalseCall
/-! # The pairs of points that a host and the world free read for one value -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {i w : ℕ} {N : Naming L kem} {s s' : State N} {v : Vault L kem}
  {l l' : List (Mark L kem.CT)} {h : Label L kem.CT} {k : Key} {y : PrfIn kem.CT} {I I' : Option Digest → Prop} {κ : Pairs L kem}

/-- An input with two points. -/
abbrev Duo (L : Line) (kem : Kem) := Σ x : PrfIn kem.CT, Pt (Cell.Ans (L := L) (kem := kem)) x.Ans × Pt (Cell.Ans (L := L) (kem := kem)) x.Ans
/-- The place of a name, the point of the public table, and a further point. -/
def pl (I : Option Digest → Prop) (h : Label L kem.CT) (x : PrfIn kem.CT) : Pt (Cell.Ans (L := L) (kem := kem)) x.Ans :=
  ⟨.inl (place I h x).1, (place I h x).2⟩
def op (k : Key) (x : PrfIn kem.CT) : Pt (Cell.Ans (L := L) (kem := kem)) x.Ans := ⟨.inl (.own (.inl (.inl k, x))), id⟩
def rk (k : Key) (x : PrfIn kem.CT) (j : ℕ) : Pt (Cell.Ans (L := L) (kem := kem)) x.Ans := ⟨.inr (k, x, j), id⟩
/-- The number of handles with the name k that may go with x. -/
def State.count (s : State N) (k : Key) (x : PrfIn kem.CT) : ℕ := #{η | s.f η = k ∧ N.may η x}
theorem rank_eq (n : ¬ s.Hit k y) : s.rank k y = s.count k y :=
  congrArg card (filter_congr fun η _ => and_iff_right_of_imp fun z => not_not.1 fun u => n ⟨η, u, z⟩)
theorem rank_lt (n : s.Hit k y) : s.rank k y < s.count k y := by
  obtain ⟨η, u, z⟩ := n
  exact card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ a => a.2)).2 ⟨η, by simpa using z, by simp [u]⟩)
theorem shut_mono {a b} (o : a ≤ b) (z : Steady.Shut a h) : Steady.Shut b h := by
  rcases h with _ | ⟨_, _ | _⟩ | ⟨_, _ | _, _, _⟩ | _ | _ <;> exact le_trans z o
theorem place_ne {x} : (place I h x).1 ≠ .own (.inl (.inl k, y)) := fun e => by
  rcases place_cases I h x with z | ⟨_, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ | ⟨_, _, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ <;> rw [z] at e
  · cases e
  · exact signed_ne.1 _ e
  all_goals cases e
variable (i w) in
/-- The step and the level of the host. -/
structure Level : Prop where (one : 1 ≤ i) (three : i ≠ 3) (near : w = i - 1 ∨ w = i)
theorem Level.le (a : Level i w) : w ≤ i := by have := a.near; omega
theorem Level.step (a : Level i w) (z : Steady.Shut i h) (n : ¬ Steady.Shut w h) : ¬ Sealed h ∧ ¬ Steady.Shut (i - 1) h := by
  have e : w = i - 1 := a.near.resolve_right fun e => n (e ▸ z)
  refine ⟨fun p => ?_, e ▸ n⟩
  cases h <;> try exact p
  have := a.three; simp only [Steady.Shut] at z n; omega
variable (i w s I l) in
/-- The pairs for a value under a name that level i hides, for a public value that no hidden handle names, and for a look at a hit point. -/
def Licensed (c : Duo L kem) : Prop :=
  (∃ h k x, Owns l k x h ∧ Steady.Shut i h ∧ c = ⟨x, if Steady.Shut w h then pl I h x else op k x, pl I h x⟩) ∨
  (∃ k x, ¬ s.Hit k x ∧ (∀ h, Steady.Shut i h → ¬ Steady.Shut w h → ¬ Owns l k x h) ∧ c = ⟨x, op k x, rk k x (s.count k x)⟩) ∨
  ∃ k x j, j < s.count k x ∧ c = ⟨x, rk k x j, rk k x j⟩
/-- Two such pairs share no point. -/
theorem Licensed.apart (a : Level i w) (n : ¬ Spoilt i l) (f : Fine l) {c c' : Duo L kem} (p : Licensed i w s l I c) (p' : Licensed i w s l I c')
    (m : c'.2.1.1 = c.2.1.1 ∨ c'.2.2.1 = c.2.2.1) : c' = c := by
  rcases p with ⟨h, k, x, o, z, rfl⟩ | ⟨k, x, o, z, rfl⟩ | ⟨k, x, j, o, rfl⟩ <;>
    rcases p' with ⟨h', k', x', o', z', rfl⟩ | ⟨k', x', o', z', rfl⟩ | ⟨k', x', j', o', rfl⟩
  · have same (e : (place I h' x').1 = (place I h x).1) : (⟨x', if Steady.Shut w h' then pl I h' x' else op k' x', pl I h' x'⟩ : Duo L kem) =
        ⟨x, if Steady.Shut w h then pl I h x else op k x, pl I h x⟩ := by
      obtain ⟨rfl, rfl, e'⟩ := one_place n o' o e
      by_cases u : Steady.Shut w h'
      · simp only [u, if_true]
      · rw [e' fun p => (a.step z u).1 ((owns_shape f o).2 p)]
    refine m.elim (fun m => ?_) fun m => same (Sum.inl.inj m)
    by_cases u : Steady.Shut w h <;> by_cases u' : Steady.Shut w h' <;> simp only [u, u', if_true, if_false] at m
    · exact same (Sum.inl.inj m)
    · exact absurd (Sum.inl.inj m).symm place_ne
    · exact absurd (Sum.inl.inj m) place_ne
    · cases m; rw [one_owner n o o' fun p => (a.step z u).1 ((owns_shape f o).2 p)]
  · refine m.elim (fun m => ?_) nofun
    by_cases u : Steady.Shut w h <;> simp only [u, if_true, if_false] at m
    · exact absurd (Sum.inl.inj m).symm place_ne
    · cases m; exact absurd o (z' h z u)
  · refine m.elim (fun m => ?_) nofun
    by_cases u : Steady.Shut w h <;> simp only [u, if_true, if_false] at m <;> cases m
  · refine m.elim (fun m => ?_) nofun
    by_cases u : Steady.Shut w h' <;> simp only [u, if_true, if_false] at m
    · exact absurd (Sum.inl.inj m) place_ne
    · cases m; exact absurd o' (z h' z' u)
  · rcases m with m | m
    · cases m; rfl
    · obtain ⟨rfl, m'⟩ := Prod.mk.inj (Sum.inr.inj m); obtain ⟨rfl, -⟩ := Prod.mk.inj m'; rfl
  · refine m.elim nofun fun m => ?_
    obtain ⟨rfl, m'⟩ := Prod.mk.inj (Sum.inr.inj m); obtain ⟨rfl, rfl⟩ := Prod.mk.inj m'; exact absurd o' (lt_irrefl _)
  · refine m.elim (fun m => ?_) nofun
    by_cases u : Steady.Shut w h' <;> simp only [u, if_true, if_false] at m <;> cases m
  · refine m.elim nofun fun m => ?_
    obtain ⟨rfl, m'⟩ := Prod.mk.inj (Sum.inr.inj m); obtain ⟨rfl, rfl⟩ := Prod.mk.inj m'; exact absurd o (lt_irrefl _)
  · rcases m with m | m <;> cases m <;> rfl
theorem covers_hit {y'} (c : s.Covers h k y') (o : s.v.Hidden h) (t : tagOf y' = tagOf y) : s.Hit k y := by
  obtain ⟨η, e, m, p, j, a⟩ := c
  refine ⟨η, fun ⟨p', j', z⟩ => ?_, e, m y t.symm⟩
  obtain rfl : p = p' := Option.some.inj (j.symm.trans j')
  rcases a with rfl | rfl; exacts [z.elim o.1 o.2, z.elim o.2 o.1]
variable (i s l l') in
/-- Each new read under a hidden name of step i has a handle. -/
def Backed : Prop := ∀ h k y, Claimed l' h k y → Steady.Shut i h → ¬ Steady.Shut (i - 1) h → Claimed l h k y ∨ s.v.Hidden h ∧ s.Covers h k y
theorem Licensed.move (a : Level i w) {c} (p : Licensed i w s l I c) (sub : l ⊆ l') (b : Backed i s l l') (f : s'.f = s.f)
    (hit : ∀ k x, s'.Hit k x → s.Hit k x) (stay : ∀ h k x, Owns l k x h → place I' h x = place I h x) : Licensed i w s' l' I' c := by
  have count (k x) : s'.count k x = s.count k x := by simp only [State.count, f]
  rcases p with ⟨h, k, x, o, z, rfl⟩ | ⟨k, x, o, z, rfl⟩ | ⟨k, x, j, o, rfl⟩
  · exact .inl ⟨h, k, x, owns_mono o sub, z, by rw [show pl I' h x = pl I h x by rw [pl, stay h k x o]; rfl]⟩
  · refine .inr (.inl ⟨k, x, mt (hit k x) o, fun h u u' ⟨y, t, m⟩ => ?_, by rw [count]⟩)
    exact (b h k y m u (a.step u u').2).elim (fun m => z h u u' ⟨y, t, m⟩) fun m => o (covers_hit m.2 m.1 t)
  · exact .inr (.inr ⟨k, x, j, count k x ▸ o, rfl⟩)
variable (i κ s) in
/-- What holds of the state while the comparison goes on. -/
structure Good : Prop where
  sane : ∃ Q, Sane κ Q s.ρ.room (s.v, s.l)
  kept : ∀ a k b c, .kept a k b c ∈ s.l → a ∈ s.v.fallen → .used (.hk a) k (.coinKey b c) true ∈ s.v.log
  joined : ∀ rid, .joined rid ∈ s.l → s.v.inner rid ≠ none
  covers : ∀ h k y, Claimed s.l h k y → Steady.Shut i h → ¬ Steady.Shut (i - 1) h → s.v.Hidden h → s.Covers h k y
theorem shown_some {y'} (m : .used h k y' true ∈ v.log) (t : tagOf y' = tagOf y) (o : ¬ v.Hidden h) : v.shown k y ≠ none := fun e => by
  simpa [t, o] using List.findSome?_eq_none_iff.1 e _ m
theorem point_eq {pub : Points N} {r} (a) : point a pub s (r, k, y) = (within a r).elim (pub s (r, k, y)) (pl s.v.Inner · y) := rfl
theorem within_some {a} : within a (some h) = if Steady.Shut a h then some h else none := by simp [within, Option.filter]
/-- A read under a hidden name that it claims, or under the name that is shown, takes such a pair. -/
theorem Good.read (g : Good i s κ) (a : Level i w) (n : ¬ Spoilt i l) (f : Fine l) (sub : s.l ⊆ l) (b : Backed i s s.l l) {r}
    (form : (∃ h, r = some h ∧ s.v.Hidden h ∧ Claimed l h k y) ∨ r = s.v.shown k y) (miss : within i r = none → ¬ s.Hit k y) :
    Licensed i w s l s.v.Inner ⟨y, point w open' s (r, k, y), point i ranked s (r, k, y)⟩ := by
  obtain ⟨Q, q⟩ := g.sane
  have shown {h} (e : s.v.shown k y = some h) : Owns l k y h :=
    let ⟨_, y', t, m⟩ := shown_spec e; ⟨y', t, _, sub (q.mem.2 m), rfl, rfl, rfl⟩
  rw [point_eq, point_eq]
  by_cases o : ∃ h, r = some h ∧ Steady.Shut i h
  · obtain ⟨h, rfl, z⟩ := o
    refine .inl ⟨h, k, y, form.elim (fun ⟨_, e, _, m⟩ => ⟨y, rfl, Option.some.inj e ▸ m⟩) fun e => shown e.symm, z, ?_⟩
    simp only [within_some, z, if_true]
    split <;> rfl
  have none {a} (u : a ≤ i) : within a r = none := by
    rcases r with _ | h; · rfl
    rw [within_some, if_neg fun z => o ⟨h, rfl, shut_mono u z⟩]
  have miss := miss (none le_rfl)
  refine .inr (.inl ⟨k, y, miss, fun h z z' ⟨y', t, m⟩ => ?_, by rw [none a.le, none le_rfl, ← rank_eq miss]; rfl⟩)
  have st := a.step z z'
  have np : ¬ Paired y := fun p => st.1 ((owns_shape f ⟨y', t, m⟩).2 p)
  have open' : ¬ s.v.Hidden h := fun u => miss (covers_hit ((b h k y' m z st.2).elim (fun m => g.covers h k y' m z st.2 u) (·.2)) u t)
  rcases form with ⟨h', -, u, m'⟩ | rfl
  · exact open' (one_owner n ⟨y, rfl, m'⟩ ⟨y', t, m⟩ np ▸ u)
  obtain ⟨e, j, c⟩ := (b h k y' m z st.2).resolve_right fun u => open' u.1
  have used : .used h k y' true ∈ s.v.log := by
    rcases claims_cases c with rfl | ⟨a, _, _, rfl, rfl, rfl⟩
    exacts [q.mem.1 j, g.kept _ _ _ _ j (not_not.1 fun u => open' ⟨u, u⟩)]
  obtain ⟨h', e'⟩ := Option.ne_none_iff_exists'.1 (shown_some used t open')
  exact o ⟨h', e', one_owner n ⟨y', t, m⟩ (shown e') np ▸ z⟩

/-! ## One call -/
variable {x : Door L kem} {G : (c : Sight N) → c.Ans}
theorem backed_early (m : ¬ s.Misfit F i x) : Backed i s s.l (early F s.v s.l x) := fun h k y c z z' =>
  (claimed_early F c).imp_right fun ⟨o, j⟩ => ⟨o, not_not.1 fun u => m (.inl ⟨h, k, y, j, o, z, z', u⟩)⟩
theorem Good.honest (g : Good i s κ) {a ek c} (o : s.ρ.Lets (kem := kem) (.key a ek c)) : a ∉ s.v.fallen := let ⟨_, q⟩ := g.sane; mt (q.fallen a).1 o.1.1
theorem Good.late (g : Good i s κ) (o : s.ρ.Lets x) (m : ¬ s.Misfit F i x) (n : ¬ Spoilt i (pass F i G x s).2.l) :
    Backed i s (early F s.v s.l x) (pass F i G x s).2.l := fun h k y c _ z' => by
  rw [pass_l] at c n
  rcases claimed_late F c with u | ⟨a, ek, r, rid, handle, share, j, d, rfl, rfl, rfl, rfl⟩ | ⟨a, share, b, d, rfl, rfl, rfl⟩
  · exact .inl u
  · exact .inr ⟨⟨g.honest o, g.honest o⟩, not_not.1 fun u => m (.inr ⟨_, _, _, _, _, _, _, rfl, z', d, u⟩)⟩
  · rcases List.mem_append.1 (kept_of n c) with u | u
    · obtain ⟨-, _, _, _, _, _, e⟩ := kept_added F _ u; cases e
    · exact .inl ⟨_, List.mem_append_right _ (List.mem_append_right _ u), rfl, rfl, rfl⟩
theorem Backed.trans {l''} (a : Backed i s l l') (b : Backed i s l' l'') : Backed i s l l'' := fun h k y c z z' =>
  (b h k y c z z').elim (fun c => a h k y c z z') .inr
theorem turn_inner (g : Val L kem) (x v) : (turn F g x v).2.inner = v.inner ∨ ∃ rid b, x = .join rid b := by
  rcases x with _ | _ | _ | _ | _
  exacts [.inl (turn_key ..).2.2.2.1, .inl rfl, .inl rfl, .inr ⟨_, _, rfl⟩, .inl rfl]
theorem join_keep {rid b d} (z : v.inner d ≠ none) : (v.join rid b).inner d = v.inner d := by
  by_cases e : d = rid
  · subst e; obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 z; simp [Vault.join, e]
  · exact update_of_ne e ..
variable (stays : ∀ x v γ c η e, γ.tied η = some e → (N.plant x v γ c).tied η = some e)
include stays
theorem hit_pass (o : (pass F i G x s).2.Hit k y) : s.Hit k y :=
  let ⟨η, u, z⟩ := o; ⟨η, fun ⟨e, j, p⟩ => u ⟨e, stays _ _ _ _ _ _ j, p.imp (fun p => (turn_fallen ..).2 (.inl p)) fun p => (turn_fallen ..).2 (.inl p)⟩, z⟩
theorem Good.pass (g : Good i s κ) (o : s.ρ.Lets x) (m : ¬ s.Misfit F i x) (n : ¬ Spoilt i (pass F i G x s).2.l) : Good i (pass F i G x s).2 κ := by
  obtain ⟨Q, q⟩ := g.sane
  have b := (backed_early m).trans (g.late o m n)
  have log {e} (j : e ∈ s.v.log) : e ∈ (Named.pass F i G x s).2.v.log := turn_log .. ▸ List.mem_append_right _ j
  refine ⟨⟨Q, pass_l F i G x s ▸ sane_step F _ q o.1⟩, fun a k c d j u => ?_, fun rid j => ?_, fun h k y c z z' u => ?_⟩
  · rw [pass_l] at j n
    rcases List.mem_append.1 j with j' | j'
    · obtain ⟨-, _, _, _, _, _, rfl⟩ := kept_added F _ j'
      exact absurd (((turn_fallen ..).1 u).resolve_right nofun) (g.honest o)
    rcases (turn_fallen ..).1 u with u | ⟨share, rfl⟩
    · exact log (g.kept _ _ _ _ j' u)
    obtain ⟨e, z⟩ := Option.ne_none_iff_exists'.1 (q.kept _ _ _ _ j').2
    have new : Event.used (.hk a) (s.v.ring a).hk (.coinKey e.2.1 (record F a.2 share e.2.2 (s.v.ring a).held)) true ∈
        news F (fun ρ => G (planted G (.fall a share) s, ρ)) (.fall a share) s.v := by simp only [news]; rw [show s.v.origin a = some e from z]; exact List.mem_cons_self
    cases one_kept n j (kept_of n ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, new, rfl⟩))), rfl, rfl, rfl⟩)
    exact turn_log .. ▸ List.mem_append_left _ new
  · rw [pass_l] at j
    rcases turn_inner (F := F) (fun ρ => G (planted G x s, ρ)) x s.v with e | ⟨rid', c, rfl⟩
    · refine fun z => g.joined rid ((List.mem_append.1 j).resolve_left fun j => ?_) (e ▸ z)
      rcases x with ⟨_, _, c⟩ | _ | _ | ⟨d, c⟩ | _
      case join =>
        obtain rfl : rid = d := by simpa [added, noted, news, warned] using j
        simp [Named.pass, State.after, turn, Vault.join] at z
      all_goals
        simp only [added, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at j
        rcases j with j | j
        · unfold noted at j; split at j <;> (try split at j) <;> simp_all
        · obtain ⟨_, _, _, -, z | ⟨_, _, _, _, _, _, -, z⟩⟩ := mem_warned j <;> cases z
    · rcases List.mem_cons.1 j with j | j
      · cases j; simp [Named.pass, State.after, turn, Vault.join]
      · exact (join_keep (g.joined rid j)).trans_ne (g.joined rid j)
  · have u' : s.v.Hidden h := u.imp (mt fun p => (turn_fallen ..).2 (.inl p)) (mt fun p => (turn_fallen ..).2 (.inl p))
    obtain ⟨η, e, p, d, j, al⟩ := (b h k y c z z').elim (fun c => g.covers h k y c z z' u') (·.2)
    exact ⟨η, e, p, d, stays _ _ _ _ _ _ j, al⟩
/-- The pairs of the first phase stay such pairs after the call. -/
theorem Good.carry (g : Good i s κ) (a : Level i w) (n : ¬ Spoilt i l) (f : Fine l) (sub : l ⊆ (Named.pass F i G x s).2.l)
    (b : Backed i s l (Named.pass F i G x s).2.l) (j : ∀ rid c, x = .join rid c → l = s.l) {c} (p : Licensed i w s l s.v.Inner c) :
    Licensed i w (Named.pass F i G x s).2 (Named.pass F i G x s).2.l (Named.pass F i G x s).2.v.Inner c := by
  refine p.move a sub b rfl (fun _ _ => hit_pass stays) fun h k y o => ?_
  rcases turn_inner (F := F) (fun ρ => G (planted G x s, ρ)) x s.v with e | ⟨rid, c, rfl⟩
  · exact congrArg (place · h y) (funext fun o => congrArg (fun (f : Digest → Option Bool) => ∀ rid ∈ o, f rid = some true) e)
  · obtain rfl := j _ _ rfl
    exact place_stays n f o fun o z => propext (forall₂_congr fun d m => by
      rw [show (Named.pass F i G (.join rid c) s).2.v.inner d = s.v.inner d from join_keep (g.joined d (z d m))])
end Graupel.Reshare.Moves.Named
