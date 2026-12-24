import Ogive.Proof.Three.OrderBlocks
/-! # Calls of the clerk for lists keep the order of steps -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Function Common Three.Front Clerk MarksStep
variable {Γ : Setting} {v : Way} {β β' : Books Γ} {e e' : Extra Γ} {i : Γ.Party} {k : Desk Γ} {a : Rho × Mat} {x₀ : Option Pair}

theorem forall₂_mapM {α γ : Type} {f : α → Option γ} {l : List α} {r : List γ} (h : l.mapM f = some r) : List.Forall₂ (fun x y => f x = some y) l r := by
  induction l generalizing r with
  | nil => cases h; exact .nil
  | cons x l ih =>
    rw [List.mapM_cons] at h
    cases a : f x <;> cases b : l.mapM f <;> rw [a, b] at h <;> cases h
    exact .cons a (ih b)
theorem close_set (d p P o) : ((k.setList d none).setPool p P).setList d o = (k.setPool p P).setList d o := by
  simp only [Keeper.setList, Keeper.setPool, update_idem]
theorem at_some {d l} (t : Tidy v β e) (h : β.lists (i, d) = some l) : β.key ≠ none ∧ β.at i d ≠ none := by
  obtain ⟨P, m, -⟩ := t.lists.lists _ _ _ h
  have := (t.blocks.pools _ _ m).2.1
  refine ⟨fun c => by simp [c] at this, ?_⟩
  simp [Books.at, Books.seat, h, show β.pools l.pid = some P from m]
variable {d₁ : Hash} {P : Pool Γ} (h : Kept β e i k) (t : Tidy v β e)
include h t
theorem list_pre {r : Ask .three Γ} {l} (hP : k.pools r.pid = some P) (c : 1 ≤ r.places.length ∧ r.places.length ≤ 64 ∧ r.S = P.S)
    (m : r.places.mapM k.free = some l) (c' : r.places.Nodup ∧ ∀ x ∈ r.places, ∃ P' ∈ k.pools x.1, P'.S = P.S) : Pre β e (.list i r l) := by
  obtain ⟨P', hP', S, -, -, sits, -⟩ := (h.pools _ _ hP).2
  have all : List.Forall₂ (fun y (x : Attempt) => y = (x.pid, x.j) ∧ e.mark i y = some x) r.places l :=
    (forall₂_mapM m).imp fun _ _ q => ⟨(t.blocks.mark _ _ _ (h.free _ _ q)).1, h.free _ _ q⟩
  have names : l.map (fun x => (x.pid, x.j)) = r.places := by
    clear m; generalize r.places = s at all
    induction all with
    | nil => rfl
    | cons q _ ih => rw [List.map_cons, ih, q.1]
  refine ⟨P', hP', sits, c.2.2.trans S.symm, all.length_eq ▸ c.1, all.length_eq ▸ c.2.1, names, c'.1, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    have := List.Forall₂.get all (all.length_eq ▸ hn) hn
    exact this.1 ▸ this.2
  · obtain ⟨Q, hQ, s⟩ := c'.2 _ (names ▸ List.mem_map_of_mem hx)
    obtain ⟨Q', hQ', s', -⟩ := (h.pools _ _ hQ).2
    exact ⟨Q', hQ', s'.trans (s.trans S.symm)⟩
theorem list_post {r : Ask .three Γ} {l mu y} (n : Next v a x₀ β e (.list i r l) y β' e') (fine : e'.Fine)
    (new : β.lists (i, d₁) = none) (now : (β'.lists (i, d₁)).isSome) :
    Kept β' e' i { k.setList d₁ (some ⟨r.pid, mu, l, .listed⟩) with free := fun x => if x ∈ r.places then none else k.free x } := by
  have go {β' : Books Γ} {e' : Extra Γ} {d mu'} (now : (β'.lists (i, d₁)).isSome) (c1 : β'.lists = update β.lists (i, d) (some ⟨r.pid, mu', l, r⟩))
      (c2 : β'.pools = β.pools ∧ β'.sent = β.sent ∧ β'.opens = β.opens ∧ β'.stages = β.stages ∧ β'.gave = β.gave)
      (c3 : e'.next = e.next ∧ e'.kits = e.kits ∧ e'.taken = e.taken ∧ e'.shown = e.shown ∧ e'.coined = e.coined ∧ e'.mark = (e.unmark i r.places).mark) :
      Kept β' e' i { k.setList d₁ (some ⟨r.pid, mu, l, .listed⟩) with free := fun x => if x ∈ r.places then none else k.free x } := by
    obtain rfl : d₁ = d := by
      by_contra c; rw [c1, update_of_ne (snd_ne c), new] at now; cases now
    obtain ⟨b1, b2, b3, b4, b5⟩ := c2; obtain ⟨e1, e2, e3, e4, e5, e6⟩ := c3
    refine h.redo (p := ⊥) (b := ⊥) (d := (· = d₁)) ⟨fun _ _ q => b1 ▸ q, fun _ _ => by rw [e1, e2]; exact ⟨rfl, rfl⟩,
      fun _ _ => by rw [b2, b3, e3]; exact ⟨rfl, rfl, id⟩, fun _ c => by rw [c1, update_of_ne (snd_ne c), b4, b5, e4, e5]; exact ⟨rfl, rfl, rfl, id, rfl⟩⟩
      (by simp only [Keeper.setList]) nofun ?_ ?_ ?_ ?_ <;> simp only [Keeper.setList]
    · exact fun _ _ q => .inr ⟨id, q⟩
    · exact fun _ _ q => .inr ⟨id, q⟩
    · intro y x q
      rw [e6]; simp only [Extra.unmark, update_self]
      split_ifs at q ⊢; exact h.free _ _ q
    · refine fun _ _ q => (upd_some q).imp (fun c => ⟨c.1, ?_⟩) id
      obtain ⟨rfl, c⟩ := c; cases c
      have := t.lists.empty _ new
      exact ⟨⟨r.pid, mu', l, r⟩, by rw [c1]; simp only [update_self, Option.mem_def], rfl, rfl, b4 ▸ this.1, b5 ▸ this.2.1, e5 ▸ this.2.2.2.1⟩
  cases n with
  | dead d => exact absurd fine d
  | idle c => rw [new] at now; cases now
  | list => exact go now rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | opening => exact go now rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
omit t
theorem coin_post {c r} (n : Next v a x₀ β e (.coin i d₁ c) r β' e') (fine : e'.Fine) :
    β' = β ∧ e'.kits = e.kits ∧ Kept β' e' i (k.setList d₁ none) ∧ (r → e'.coined (i, d₁) = some c) := by
  cases n with
  | dead d => exact absurd fine d
  | idle q => obtain rfl : r = false := q; exact ⟨rfl, rfl, h.close _, nofun⟩
  | coin =>
    refine ⟨rfl, rfl, h.redo (p := ⊥) (b := ⊥) (d := (· = d₁)) ⟨fun _ _ q => q, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, id⟩,
      fun _ c => ⟨rfl, rfl, rfl, id, update_of_ne (snd_ne c) _ _⟩⟩ (by simp only [Keeper.setList]) nofun ?_ ?_ h.free ?_, fun _ => by simp only [update_self]⟩ <;>
      simp only [Keeper.setList]
    exacts [fun _ _ q => .inr ⟨id, q⟩, fun _ _ q => .inr ⟨id, q⟩, fun _ _ q => (upd_some q).imp (fun c => nomatch c.2) id]
include t
theorem score_post {rq r} {l : Listed Turn} {l'} (hl : β.lists (i, d₁) = some l') (same : l'.pid = l.pid ∧ l'.places = l.places) (hP : k.pools l.pid = some P)
    (p : Pre β e (.score i d₁ rq)) (n : Next v a x₀ β e (.score i d₁ rq) r β' e') (fine : e'.Fine) :
    Kept β' e' i ((k.setPool l.pid { P with more.next := rq.sizes.2 + r.1.length }).setList d₁
      (some { l with more := .scored (covered' β i d₁ + rq.sizes.1) r.1 })) := by
  obtain ⟨s, P', m, S, J, T, sits, nx, -⟩ := h.pools _ _ hP
  have go {β' : Books Γ} {e' : Extra Γ} {l₂ Q done y} (hat : β.at i d₁ = some (l₂, Q)) (sc : Scores β i d₁ l₂ rq done y)
      (c1 : β'.stages = update β.stages (i, d₁) (β.stages (i, d₁) ++ [y])) (c2 : e'.kits = update e.kits (i, l₂.pid) (rq.sizes.2 + y.st.places.length))
      (c3 : β'.pools = β.pools ∧ β'.sent = β.sent ∧ β'.opens = β.opens ∧ β'.lists = β.lists ∧ β'.gave = β.gave)
      (c4 : e'.next = e.next ∧ e'.taken = e.taken ∧ e'.shown = e.shown ∧ e'.coined = e.coined ∧ e'.mark = e.mark) :
      Kept β' e' i ((k.setPool l.pid { P with more.next := rq.sizes.2 + (y.st.places.map (·.1)).length }).setList d₁
        (some { l with more := .scored (covered' β i d₁ + rq.sizes.1) (y.st.places.map (·.1)) })) := by
    obtain rfl : l₂ = l' := Option.some.inj ((at_lists hat).1.symm.trans hl)
    rw [same.1] at c2
    obtain ⟨b1, b2, b3, b4, b5⟩ := c3; obtain ⟨e1, e3, e4, e5, e6⟩ := c4
    obtain ⟨_, -, gv, -, -, -, ph⟩ := p
    have start : done = covered' β i d₁ := by
      have := sc.begun
      cases rq with
      | first n kit coin => rw [this.2, covered', ph.1]; rfl
      | later n kit told => obtain ⟨z, hz, -⟩ := ph; rw [(this z hz).2.2, covered', show (β.stages (i, d₁)).getLast? = some z from hz]; rfl
      | release => exact ph.elim
    refine h.redo (p := (· = l.pid)) (b := ⊥) (d := (· = d₁)) ⟨fun _ _ q => b1 ▸ q, fun _ c => by rw [e1, c2, update_of_ne (snd_ne c)]; exact ⟨rfl, rfl⟩,
      fun _ _ => by rw [b2, b3, e3]; exact ⟨rfl, rfl, id⟩, fun _ c => by rw [c1, update_of_ne (snd_ne c), b4, b5, e4, e5]; exact ⟨rfl, rfl, rfl, id, rfl⟩⟩
      (by simp only [Keeper.setList, Keeper.setPool]) (fun _ c => c ▸ s) ?_ ?_ ?_ ?_ <;> simp only [Keeper.setList, Keeper.setPool]
    · refine fun _ _ q => (upd_some q).imp (fun c => ⟨c.1, ?_⟩) id
      obtain ⟨rfl, c⟩ := c; cases c
      exact ⟨P', b1 ▸ m, S, J, T, sits, e1 ▸ nx, by rw [c2]; simp only [update_self, List.length_map, le_refl]⟩
    · exact fun _ _ q => .inr ⟨id, q⟩
    · rw [e6]; exact h.free
    · refine fun _ _ q => (upd_some q).imp (fun c => ⟨c.1, ?_⟩) id
      obtain ⟨rfl, c⟩ := c; cases c
      exact ⟨l₂, b4 ▸ hl, same.1, same.2, b5 ▸ gv, y, by rw [c1]; simp only [update_self, List.getLast?_concat, Option.mem_def], start ▸ sc.ends, rfl⟩
  cases n with
  | dead d => exact absurd fine d
  | idle c => exact (c.elim (at_some t hl).1 (at_some t hl).2).elim
  | scoreDigest _ _ _ _ _ _ _ hat sc => exact go hat sc rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  | scoreName _ _ _ _ _ hat sc => exact go hat sc rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
  | close _ _ _ _ _ _ _ hat sc => exact go hat sc rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem release_post {n told r done numbers c} {l : Listed Turn} (hl : k.lists d₁ = some l) (ph : l.more = .scored done numbers) (hc : numbers[n - 1]? = some c)
    (nx : Next v a x₀ β e (.release i d₁ n told) r β' e') (fine : e'.Fine) : Kept β' e' i (k.setList d₁ (some { l with more := .released c })) := by
  obtain ⟨l', m, s1, s2, turn⟩ := h.lists _ _ hl
  rw [ph] at turn
  obtain ⟨gv, y, hy, -, nums⟩ := turn
  have go {β' : Books Γ} {e' : Extra Γ} {pb z keys} (c1 : β'.gave = update β.gave (i, d₁) (some ⟨n, told, pb, z, keys⟩))
      (c3 : β'.pools = β.pools ∧ β'.sent = β.sent ∧ β'.opens = β.opens ∧ β'.lists = β.lists ∧ β'.stages = β.stages)
      (c4 : e'.next = e.next ∧ e'.kits = e.kits ∧ e'.taken = e.taken ∧ e'.shown = e.shown ∧ e'.coined = e.coined ∧ e'.mark = e.mark) :
      Kept β' e' i (k.setList d₁ (some { l with more := .released c })) := by
    obtain ⟨b1, b2, b3, b4, b5⟩ := c3; obtain ⟨e1, e2, e3, e4, e5, e6⟩ := c4
    refine h.redo (p := ⊥) (b := ⊥) (d := (· = d₁)) ⟨fun _ _ q => b1 ▸ q, fun _ _ => by rw [e1, e2]; exact ⟨rfl, rfl⟩,
      fun _ _ => by rw [b2, b3, e3]; exact ⟨rfl, rfl, id⟩, fun _ c => by rw [c1, update_of_ne (snd_ne c), b4, b5, e4, e5]; exact ⟨rfl, rfl, rfl, id, rfl⟩⟩
      (by simp only [Keeper.setList]) nofun ?_ ?_ ?_ ?_ <;> simp only [Keeper.setList]
    · exact fun _ _ q => .inr ⟨id, q⟩
    · exact fun _ _ q => .inr ⟨id, q⟩
    · rw [e6]; exact h.free
    · refine fun _ _ q => (upd_some q).imp (fun c => ⟨c.1, ?_⟩) id
      obtain ⟨rfl, c⟩ := c; cases c
      refine ⟨l', b4 ▸ m, s1, s2, by rw [c1]; simp only [update_self, Option.isSome_some], fun q => ?_, ?_⟩
      · have := t.lists.shown _ (e4 ▸ q); rw [gv] at this; cases this
      · rw [← nums, List.getElem?_map] at hc
        unfold called; rw [c1, b5, update_self, show (β.stages _).getLast? = some y from hy]
        simp only [Option.bind_some, hc, Option.getD_some]
  cases nx with
  | dead d => exact absurd fine d
  | idle c => exact (c.elim (at_some t m).1 (at_some t m).2).elim
  | _ => exact go rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
omit t
theorem shows_post {value r pid mu places c} (hl : k.lists d₁ = some ⟨pid, mu, places, .released c⟩) (nx : Next v a x₀ β e (.shows i d₁ value) r β' e')
    (fine : e'.Fine) : Kept β' e' i (if r then (k.setList d₁ none).release (places.drop (c + 1)) else k.setList d₁ none) := by
  have shut : Kept β { e with shown := (i, d₁) :: e.shown } i (k.setList d₁ none) := by
    refine h.redo (p := ⊥) (b := ⊥) (d := (· = d₁)) ⟨fun _ _ q => q, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, id⟩,
      fun _ c => ⟨rfl, rfl, rfl, fun m => (List.mem_cons.1 m).resolve_left (snd_ne c), rfl⟩⟩ (by simp only [Keeper.setList]) nofun ?_ ?_ h.free ?_ <;>
      simp only [Keeper.setList]
    exacts [fun _ _ q => .inr ⟨id, q⟩, fun _ _ q => .inr ⟨id, q⟩, fun _ _ q => (upd_some q).imp (fun c => nomatch c.2) id]
  cases nx with
  | dead d => exact absurd fine d
  | idle q => rw [q.2]; exact h.close _
  | showsNo => exact shut
  | shows hat =>
    obtain ⟨l', m, -, s2, -, -, cl⟩ := h.lists _ _ hl
    obtain rfl := Option.some.inj ((at_lists hat).1.symm.trans m)
    rw [if_pos rfl, cl, s2]
    refine shut.redo (p := ⊥) (b := ⊥) (d := ⊥) ⟨fun _ _ q => q, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, id⟩, fun _ _ => ⟨rfl, rfl, rfl, id, rfl⟩⟩
      (by simp only [Keeper.release]) nofun ?_ ?_ (released shut.free) ?_ <;> simp only [Keeper.release] <;> exact fun _ _ q => .inr ⟨id, q⟩
end Ogive.Three.Proof.OrderStep
