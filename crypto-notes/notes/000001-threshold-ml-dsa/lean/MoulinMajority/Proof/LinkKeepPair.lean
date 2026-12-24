import MoulinMajority.Proof.LinkKeepCall
noncomputable section
namespace MoulinMajority.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G}

theorem getD_of {α : Type} {l : List α} {n : ℕ} {a d : α} (h : l[n]? = some a) : l.getD n d = a := by simp [List.getD, h]
theorem get_last {α : Type} (l : List α) (a : α) : (l ++ [a])[l.length]? = some a := by simp
variable (s σ) in
def Paired' (o : Link G) (j : Party G) (y ct : Bytes) (n : ℕ) : Prop := if j ∈ G.corrupt then ∃ b, (sh σ).pairs[n]? = some (.inr b) else
  ∃ c a, (sh σ).pairs[n]? = some (.inl c) ∧ Belongs s σ c o.party j ∧ (sh σ).kems[(o.sent j).2]? = some (.inl a) ∧
    (c = a ∧ (∃ b, ((a, encode (xOf o j y ct)), b, encode (yOf o j y ct)) ∈ (sh σ).edges ∧
      ((∃ o' ∈ origins s, o'.party = j ∧ o'.parts = o.parts ∧ (o'.sent o.party).1 = ct) → b.isLeft)) ∨
    ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges)
theorem Paired'.mono {o j y ct n} (h : Grows s σ s σ') (u : Paired' s σ o j y ct n) : Paired' s σ' o j y ct n := by
  unfold Paired' at *; split_ifs at * with c
  · exact u.imp fun _ => get_of_prefix h.pairs
  · obtain ⟨c, a, a1, a2, a3, a4⟩ := u
    exact ⟨c, a, get_of_prefix h.pairs a1, a2.mono h, get_of_prefix h.kems a3,
      a4.imp (fun x => ⟨x.1, x.2.imp fun _ m => ⟨h.edges m.1, m.2⟩⟩) (h.edges ·)⟩
theorem ok_pair (oc : OpenCalm) (pc : PairCalm) (ok : k.Ok) (i : Inv k g s σ) {o j y ct} (mo : o ∈ origins s) (mj : j ∈ targets o)
    (cx : Ctx σ o y) (len : ct.length = 1568) (rep : Replied s o.first)
    (new : ∀ a, (sh σ).kems[(o.sent j).2]? = some (.inl a) → a ∉ (sh σ).edges.map (·.1.1)) :
    Ok k g (down (.sec (.pair (k.host o.party) ct (o.sent j).2 (xOf o j y ct) (yOf o j y ct)))) s σ fun n s' σ' =>
      s' = s ∧ Still k g s σ σ' ∧ Paired' s σ' o j y ct n ∧ (sh σ').kems = (sh σ).kems ∧ ∀ a ∈ (sh σ').edges.map (·.1.1),
        a ∈ (sh σ).edges.map (·.1.1) ∨ (sh σ).kems[(o.sent j).2]? = some (.inl a) := ok_assume fun x => ok_down fun r σ' d _ => by
  obtain ⟨z, ⟨a0, a1⟩, a3⟩ := d.1
  have m := ((i.1.made o mo).1.sent j mj).2
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c] at m; obtain ⟨b, m⟩ := m
    simp only [Log.note, getD_of m] at a1 a3; obtain ⟨b', a1⟩ := a1
    obtain ⟨u1, u2, u3⟩ := calm_open oc ok i x (b := (sh σ).dec k (k.host o.party) ct) (y := yOf o j y ct)
      fun c' _ => .inr ⟨o, mo, j, mj, c, y, ct, cx, len, rfl⟩
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
    have h' := sec_grows i d (fun _ m => u2 ▸ m) (pairs := List.prefix_append ..)
    exact ⟨rfl, sec_still i d h' u1 (fun _ m => .inl (u2 ▸ m)) (opened := fun p m => (u3 p m).imp_right (·.mono h')),
      (if_pos c).mpr ⟨_, get_last ..⟩, rfl, fun _ m => .inl m⟩
  · rw [if_neg c] at m; obtain ⟨a, m, -⟩ := m
    obtain ⟨p1, p2, p3⟩ := pc G k g s σ ok i.1 x o mo j mj c y ct a cx len m (new a m)
    simp only [Log.note, getD_of m] at a1 a3
    by_cases u : ∃ c, (sh σ).dec k (k.host o.party) ct = .inl c ∧ ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges
    · rw [if_pos u] at a1 a3; obtain ⟨c', e1, e2⟩ := u
      rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
      have h' := sec_grows i d (pairs := List.prefix_append ..)
      exact ⟨rfl, sec_still i d h' i.1.calm.1, (if_neg c).mpr ⟨c', a, e1 ▸ get_last .., (p1 c' e2).2.mono h', m, .inr e2⟩, rfl,
        fun _ m => .inl m⟩
    · rw [if_neg u] at a1 a3; obtain ⟨q1, q2⟩ := p2 u
      rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
      have h' := sec_grows i d (pairs := List.prefix_append ..) (edges := List.subset_append_left ..)
      refine ⟨rfl, sec_still i d h' ?_ (edges := .inr ⟨⟨?_, fun e me => (List.mem_append.1 me).imp_right fun me => ?_⟩, fun a₁ x₁ c₁ y₁ m₁ m₂ => ?_⟩),
        (if_neg c).mpr ⟨a, a, get_last .., ⟨o, mo, j, mj, m, .inl ⟨rfl, rfl⟩⟩, m, .inl ⟨rfl, _, List.mem_append_right _ (List.mem_singleton_self _), p3⟩⟩,
        rfl, fun a' m' => ?_⟩
      · simp only [i.1.calm.1, decide_eq_false (not_or.2 ⟨new a m, not_or.2 ⟨q1, q2⟩⟩), Bool.and_false, Bool.or_false]
      · simp only [List.map_append, List.map_singleton]
        exact List.nodup_append.2 ⟨i.1.edges.1, List.nodup_singleton _, fun _ u _ v e => new a m (List.mem_singleton.1 v ▸ e ▸ u)⟩
      · obtain rfl := List.mem_singleton.1 me
        refine ⟨o, mo, j, mj, c, m, rep, y, ct, cx.mono h', len, rfl, rfl, fun a' e => ?_⟩
        simp only [HiddenStore.dec] at e
        rcases f : (sh σ).cts.idxOf? (k.host o.party, ct) with _ | n <;> rw [f] at e <;> cases e
        exact List.idxOf?_eq_some_iff.1 f |>.elim fun l w => by simp [List.getElem?_eq_getElem l, w.1]
      · rcases List.mem_append.1 m₁ with n₁ | n₁ <;> rcases List.mem_append.1 m₂ with n₂ | n₂
        · exact i.1.once _ _ _ _ n₁ n₂
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg (·.1) (List.mem_singleton.1 n₂))
          exact q2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) n₁))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg (·.1) (List.mem_singleton.1 n₁))
          exact q2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) n₂))
        · have e₁ := List.mem_singleton.1 n₁; have e₂ := List.mem_singleton.1 n₂
          exact q2 (List.mem_cons.2 (.inl ((congrArg (fun e => (Sum.inl e.1.1, e.1.2)) e₁).symm.trans (congrArg (·.2) e₂))))
      · simp only [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at m'
        exact m'.imp_right fun e => by rw [e]; exact m
theorem ok_run (i : Inv k g s σ) {n y e} (p : (sh σ).pairs[n]? = some e) : Ok k g (down (.sec (.run n y))) s σ fun r s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ e.elim (fun c => ∃ c', (sh σ').names[r]? = some (.inl c') ∧ ((c, encode y), c') ∈ (sh σ').made)
      fun _ => ∃ b, (sh σ').names[r]? = some (.inr b) := ok_down fun r σ' d _ => by
  obtain ⟨z, ⟨a0, a1⟩, a3⟩ := d.1
  rw [getD_of p] at a1
  rcases e with c | b
  · rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
    have h' := sec_grows i d (names := List.prefix_append ..) (made := List.subset_append_left ..)
    refine ⟨rfl, sec_still i d h' i.1.calm.1 (names := .inr ?_), _, get_last .., List.mem_append_right _ (List.mem_singleton_self _)⟩
    have N := i.1.names
    simp only [sh, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton] at N ⊢
    rcases f : σ.1.2.1.made.lookup (c, encode y) with _ | e
    · have n : ∀ x ∈ σ.1.2.1.made, x.1 ≠ (c, encode y) := fun x m e => by
        have := List.lookup_eq_none_iff.1 f x m; simp [e] at this
      rintro x (m | rfl)
      · refine ⟨(N.1 x m).1.trans (Nat.lt_succ_self _), (N.1 x m).2.1, ?_⟩
        rintro x' (m' | rfl)
        exacts [(N.1 x m).2.2 x' m', iff_of_false (n x m) (N.1 x m).1.ne]
      · refine ⟨Nat.lt_succ_self _, fun m => (N.2 _ m).ne rfl, ?_⟩
        rintro x' (m' | rfl)
        exacts [iff_of_false (n x' m').symm (N.1 x' m').1.ne', iff_of_true rfl rfl]
    · have m₀ : ((c, encode y), e) ∈ σ.1.2.1.made := by
        obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 f; rw [h]; simp
      have all (x) (m : x ∈ σ.1.2.1.made ∨ x = ((c, encode y), (some e).getD σ.1.2.1.names.length)) : x ∈ σ.1.2.1.made := m.elim id (· ▸ m₀)
      exact fun x m => ⟨(N.1 x (all x m)).1.trans (Nat.lt_succ_self _), (N.1 x (all x m)).2.1, fun x' m' => (N.1 x (all x m)).2.2 x' (all x' m')⟩
  · obtain ⟨b', a1⟩ := a1
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
    have h' := sec_grows i d (names := List.prefix_append ..)
    exact ⟨rfl, sec_still i d h' i.1.calm.1, _, get_last ..⟩
theorem ok_enc (i : Inv k g s σ) (h : Party G ⊕ Bytes) : Ok k g (down (.sec (.enc h))) s σ fun r s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ σ'.2.seen = σ.2.seen ∧ ∀ x ∈ r, x.1.length = 1568 ∧ x.2 = (sh σ).kems.length ∧ x.2 < (sh σ').kems.length ∧
      h.elim (fun h => ∃ a, (sh σ').kems[x.2]? = some (.inl a) ∧ (sh σ').cts[a]? = some (h, x.1)) fun _ => ∃ b, (sh σ').kems[x.2]? = some (.inr b) :=
  ok_down (fun r σ' d _ => by
    obtain ⟨z, a1, a3⟩ := d.1
    have K := i.1.kems
    have old {e : ℕ ⊕ Bytes} {n a : ℕ} (u : ((sh σ).kems ++ [e])[n]? = some (.inl a)) :
        (sh σ).kems[n]? = some (.inl a) ∨ n = (sh σ).kems.length ∧ e = .inl a := by
      rcases lt_or_ge n (sh σ).kems.length with l | l
      · exact .inl (by rwa [List.getElem?_append_left l] at u)
      · rw [List.getElem?_append_right l, List.getElem?_singleton] at u; split_ifs at u with w
        exact .inr ⟨by omega, Option.some.inj u⟩
    have e := (still_sec i d).2.2.2.1
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a3
    rcases a1 with ⟨rfl, rfl⟩ | ⟨ct, len, rfl, a1⟩
    · exact ⟨rfl, sec_still i d (sec_grows i d) i.1.calm.1, e, by simp⟩
    rcases h with h | key
    · obtain rfl := a1
      have h' := sec_grows i d (kems := List.prefix_append ..) (cts := List.prefix_append ..)
      refine ⟨rfl, sec_still i d h' i.1.calm.1 (kems := .inr fun n n' a u v => ?_), e, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        rcases old u with u' | ⟨rfl, u'⟩ <;> rcases old v with v' | ⟨e', v'⟩
        · exact ⟨(K n n' a u' v').1, (K n n' a u' v').2.trans (Nat.lt_succ_self _)⟩
        · exact ((K n n _ u' u').2.ne (Sum.inl.inj v').symm).elim
        · exact ((K n' n' _ v' v').2.ne (Sum.inl.inj u').symm).elim
        · exact ⟨e'.symm, Sum.inl.inj u' ▸ Nat.lt_succ_self _⟩
      · rintro _ ⟨⟩; exact ⟨len, rfl, by simp, _, get_last .., get_last ..⟩
    · obtain ⟨b, rfl⟩ := a1
      have h' := sec_grows i d (kems := List.prefix_append ..)
      refine ⟨rfl, sec_still i d h' i.1.calm.1 (kems := .inr fun n n' a u v => ?_), e, ?_⟩
      · rcases old u with u | ⟨-, ⟨⟩⟩; rcases old v with v | ⟨-, ⟨⟩⟩; exact K n n' a u v
      · rintro _ ⟨⟩; exact ⟨len, rfl, by simp, _, get_last ..⟩) fun _ => i.1.calm.1
end MoulinMajority.Linking.Keep
