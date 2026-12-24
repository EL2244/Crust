import Rime.Proof.OpenSessions.Pad.Match
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q Q' τ τ' α ι : Type} {R : Q → Type} {R' : Q' → Type}
  {w : (x : Q) → τ → PMF (R x × τ)} {w' : (x : Q') → τ' → PMF (R' x × τ')} {m : Sim ℓ W R} {m' : Sim ℓ W R'} {cap : ℕ}
  {Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop} {P O : Pend ℓ W → Prop} {n a : ℕ} {x : Two ℓ W τ τ'}
  {C' : PieceSet (setting ℓ W)} (g : Group (setting ℓ W)) (sh : Share (setting ℓ W))
set_option linter.auxLemma false in
theorem result_fun : Tries.result = fun P c N y xi U R => Tries.result.match_1 (fun _ => Tries.Result)
    (floorRule P c N y xi (le U) (le R)) (fun _ => .accept (y.1 + scale c N.1)) (fun _ => .excuse U) fun _ => .mark := rfl
theorem result_excuse {P c N y xi} {U R u : B 8} (e : Tries.result P c N y xi U R = .excuse u) : u = U := by
  rw [result_fun] at e
  beta_reduce at e
  generalize floorRule P c N y xi (le U) (le R) = v at e
  cases v <;> cases e
  rfl
theorem eager_excuse (f : Bytes → Prog Q R Out) (k : Tok ℓ W) (c pad U) :
    Leaves (fun r => ∀ j p u, r j = some (p, .excuse u) → u = U j) (eager f g sh k c pad U) := by
  unfold eager resultsOf
  refine Hop.leaves_map _ fun r j p u e => ?_
  obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 e
  exact result_excuse (Prod.mk.inj e).2
variable (H : Match w w' m m' cap Rel)
include H
theorem both_reveal (k : Tok ℓ W) (pick) (nd : k.no ∉ k.o.nums) (o : ∀ p, P p → p.1 ≠ k.no ∧ ∀ j : Index ℓ, p.1 ≠ k.o.no + 2 * j)
    (h : At Rel (fun p => P p ∨ (∃ j, p = nsAt g.gid sh.i k j) ∨ cmOf C' g.gid sh.i k p) n a x) :
    Both w w' (shows m C' g sh k pick) (shows m' C' g sh k pick) x fun _ => At Rel P n a := by
  unfold shows
  have tail (sd : Seed) (y) (h : At Rel (fun p => P p ∨ ∃ j, p = nsAt g.gid sh.i k j) n a y) :=
    (both_shows H (nsAt g.gid sh.i k) ((List.finRange _).filter (· ∈ audited ℓ.K pick))
      (((List.nodup_finRange _).filter _).map fun j j' e => Fin.ext (by simp only [nsAt] at e; omega))
      (fun p i => (o p i).2) (h.mono H (fun p i => i.imp id fun ⟨j, _, e⟩ => ⟨j, e⟩) le_rfl)).bind
      (J := fun _ => At Rel P n a) (f := fun l => pure (sd, l)) (f' := fun l => pure (sd, l)) fun _ _ i => .pure i
  split
  · refine (both_show H _ _ _ h (.inr (.inr ⟨‹_›, rfl⟩)) fun p i => ?_).bind fun sd y h => tail sd y h
    rcases i with i | ⟨j, rfl⟩
    · exact ⟨.inl i, (o p i).1⟩
    · exact ⟨.inr (.inl ⟨j, rfl⟩), fun e => nd (e ▸ nsAt_num k j)⟩
  · exact (Both.pure (I := fun _ => At Rel _ n a) (h.mono H (fun p i => i.imp id .inl) le_rfl)).bind fun sd y h => tail sd y h
theorem both_outcomes (k : Tok ℓ W) (c : Cont ℓ) (fl) (r : Results ℓ) (o : ∀ p, P p → p.1 ∉ k.o.nums)
    (u : ∀ j p U, r j = some (p, .excuse U) → U = xor (k.o.cell (live ℓ.K c.pick j)).2.2 (fl j))
    (h : At Rel (fun p => P p ∨ csOf g.gid sh.i k.o p) n a x) :
    Both w w' (outcomes m g sh k c fl r) (outcomes m' g sh k c fl r) x fun _ => At Rel P n a := by
  let pt (j : Fin ℓ.K) : Pend ℓ W := let n := live ℓ.K c.pick j; (k.o.no + 2 * n + 1, ⟨.cs g.gid sh.i n, (k.o.cell n).2⟩)
  refine (Both.each (fun i _ => At Rel (fun p => P p ∨ ∃ j : Fin ℓ.K, i ≤ j ∧ p = pt j) n a) (fun i _ y h => ?_)
    (h.mono H (fun p i => i.imp id fun ⟨j, _, e⟩ => ⟨_, e⟩) le_rfl)).mono fun _ _ h => h.mono H (fun _ => .inl) le_rfl
  have next := h.mono H (P' := fun p => P p ∨ ∃ j : Fin ℓ.K, i.val + 1 ≤ j.val ∧ p = pt j)
    (fun p e => e.imp id fun ⟨j, l, e⟩ => ⟨j, Nat.le_of_succ_le l, e⟩) le_rfl
  dsimp only
  split
  · exact .pure next
  · exact .pure next
  · rename_i p U e
    rw [u i p U e, show xor (xor _ (fl i)) (fl i) = _ from xor_invol (fl i) _]
    refine Both.map _ (both_show H _ _ _ h (.inr ⟨i, le_rfl, rfl⟩) fun p e => ?_)
    rcases e with e | ⟨j, l, rfl⟩
    · exact ⟨.inl e, fun e' => o p e (e' ▸ csOf.num (gid := g.gid) (i := sh.i) (p := pt i) ⟨_, rfl⟩)⟩
    · refine ⟨.inr ⟨j, Nat.le_of_succ_le l, rfl⟩, fun e => ?_⟩
      have : live ℓ.K c.pick j = live ℓ.K c.pick i := Fin.ext (by simp only [pt] at e; omega)
      rw [live_injective _ _ this] at l; omega
  · exact .pure next
theorem both_step (room : Room) (y : Req ℓ W) (s : Link ℓ W) (o : ∀ p, O p → p.1 ∉ s.nums) (nd : s.nums.Nodup)
    (c1 : room.offer → a + 2 * (ℓ.K + 4) ≤ cap) (c2 : room.offer → room.commit → a + 1 + 2 * (ℓ.K + 4) ≤ cap)
    (h : At Rel (fun p => O p ∨ waits C' g.gid sh.i s p) a a x) :
    Both w w' (step m C' g sh room y s) (step m' C' g sh room y s) x
      fun r z => Rel (fun p => O p ∨ waits C' g.gid sh.i r.1.2.1 p) z.K.next z := by
  have done {P P' b z} (h : At Rel P b b z) (i : ∀ p, P' p → P p) : Rel P' z.K.next z := H.mono h.1 i h.2.ge
  have stay := done h fun _ => id
  have gone {z} (h : At Rel (fun p => O p ∨ waits C' g.gid sh.i s p) a a z) :
      Rel (fun p => O p ∨ waits C' g.gid sh.i { s with other := none } p) z.K.next z :=
    done h fun p i => i.imp id fun i => i.imp id fun ⟨_, _, e, _⟩ => nomatch e
  cases y with
  | offer =>
    simp only [step]
    split
    swap
    · exact .pure stay
    rename_i c
    refine (both_offer H g sh h (c1 c.2)).bind fun b z h => .pure (done h fun p i => ?_)
    rcases i with i | ⟨_, e, i⟩ | i
    · exact .inl (.inl i)
    · cases e; exact .inr i
    · exact .inl (.inr (.inr i))
  | commit u salt S =>
    simp only [step]
    split
    swap
    · exact .pure stay
    rename_i b e
    split
    swap
    · exact .pure stay
    rename_i c
    have := c2 c.2.2.1 c.2.2.2
    refine (both_commit H g sh b salt S h (by omega)).bind fun r z h => ?_
    cases r with
    | none => exact .pure (done h fun p i => i.imp id fun i => i.imp (fun ⟨_, e, _⟩ => nomatch e) id)
    | some k =>
      obtain ⟨e1, e2, h⟩ := h
      refine (both_offer H g sh h this).bind fun b' z h => .pure (done h fun p i => ?_)
      rcases i with i | ⟨_, e', i⟩ | ⟨k', _, e', i⟩
      · exact .inl (.inl (.inl i))
      · cases e'; exact .inr i
      · cases e'
        rcases i with i | ⟨-, ⟨j, rfl⟩ | i⟩
        · exact .inl (.inl (.inr (.inl ⟨b, e, .inr (e1 ▸ i)⟩)))
        · exact .inl (.inl (.inr (.inl ⟨b, e, .inl ⟨j, by rw [nsAt, e2, e1]⟩⟩)))
        · exact .inl (.inr i)
  | reveal u pick cms sealed ctx M =>
    simp only [step]
    split
    swap
    · exact .pure stay
    rename_i k e
    split
    swap
    · exact .pure stay
    split
    swap
    · exact .pure (gone h)
    refine (both_muOf H _ _ h).bind fun mu z h => ?_
    refine (both_look H _ h).bind fun ct z h => ?_
    split
    swap
    · exact .pure (gone h)
    have e1 (b c) : m.sign sh.i sh.ks b c = pure (W.identity.sign (W.identity.gen sh.ks).2 (ascii "rime/open-65/session") b c) := by rw [H.left]; rfl
    have e2 (b c) : m'.sign sh.i sh.ks b c = pure (W.identity.sign (W.identity.gen sh.ks).2 (ascii "rime/open-65/session") b c) := by rw [H.right]; rfl
    have e3 (c) : m.renew g sh.i k c = pure (some k) := by rw [H.left]; rfl
    have e4 (c) : m'.renew g sh.i k c = pure (some k) := by rw [H.right]; rfl
    simp only [e1, e2, e3, e4, ite_self]
    refine (both_up H h (.pure _)).bind fun sig z h => ?_
    cases sig with
    | none => exact .pure (gone h)
    | some sig =>
      rw [Link.nums, e] at o nd
      obtain ⟨-, n2, n3⟩ := List.nodup_append.1 nd
      have out {p : Pend ℓ W} (i : p.1 ∉ k.no :: k.o.nums) : p.1 ≠ k.no ∧ ∀ j : Index ℓ, p.1 ≠ k.o.no + 2 * j :=
        ⟨fun e => i (e ▸ List.mem_cons_self), fun j e => i (List.mem_cons_of_mem _ (e ▸ nsAt_num (gid := g.gid) (i := sh.i) k j))⟩
      refine (Both.pure (I := fun r z' => r = some k ∧ z' = z) ⟨rfl, rfl⟩).bind fun r z' ⟨e5, e6⟩ => ?_
      subst e5 e6
      refine (both_reveal g sh H (P := fun p => O p ∨ waits C' g.gid sh.i { s with other := some (k, some ⟨mu, pick, ct, cms, sealed⟩) } p)
        k pick (List.nodup_cons.1 n2).1 (fun p i => ?_) (h.mono H (fun p i => ?_) le_rfl)).bind fun r z h => .pure (done h fun _ => id)
      · rcases i with i | ⟨b, e', i⟩ | ⟨_, _, e', i⟩
        · exact out fun c => o p i (List.mem_append_right _ c)
        · refine out fun c => n3 p.1 ?_ p.1 c rfl
          rw [show s.offer = some b from e']; exact i.elim nsOf.num csOf.num
        · cases e'
          rcases i with i | ⟨e', -⟩
          · refine ⟨fun e => (List.nodup_cons.1 n2).1 (e ▸ i.num), fun j e => ?_⟩
            obtain ⟨_, rfl⟩ := i; simp only at e; omega
          · cases e'
      · rcases i with (i | i | ⟨_, _, e', i⟩) | i
        · exact .inl i
        · exact .inr (.inl i)
        · cases e'; exact .inr (.inr ⟨k, none, e, .inl (i.elim id fun i => nomatch i.1)⟩)
        · exact .inr (.inr ⟨k, none, e, .inr ⟨rfl, i⟩⟩)
  | sign u sd sig =>
    simp only [step]
    split
    swap
    · exact .pure stay
    rename_i k c e
    split
    swap
    · exact .pure stay
    refine (Both.keep (At Rel _ a a) (fun j z h => ?_) h).bind fun v z h => ?_
    · split
      · exact both_look H _ h
      · exact .pure h
    split
    swap
    · exact .pure (gone h)
    refine (both_passed H _ h).bind fun _ z h => ?_
    refine (Both.keep (At Rel _ a a) (fun j z h => both_ask H (.floor c.ct sh.i (live ℓ.K c.pick j)) h) h).bind fun fl z h => ?_
    have e1 : m.results = eager m.f := by rw [H.left]; rfl
    have e2 : m'.results = eager m'.f := by rw [H.right]; rfl
    simp only [e1, e2, ite_self]
    refine Both.bind (I := fun r z' => z' = z ∧ ∀ j p U, r j = some (p, .excuse U) →
      U = xor (k.o.cell (live ℓ.K c.pick j)).2.2 (fl j)) (Cpl.map (Cpl.leaves (twin_eager (H.f _ _) _ _ _ _ _ _)
        (eager_excuse g sh _ _ _ _ _)) fun _ _ _ _ ⟨⟨e, e1, e2⟩, i⟩ => by subst e e1 e2; exact ⟨rfl, rfl, i⟩) fun r z' ⟨e', u⟩ => ?_
    subst e'
    split
    swap
    · exact .pure (gone h)
    rw [Link.nums, e] at o nd
    refine (both_outcomes g sh H (P := fun p => O p ∨ waits C' g.gid sh.i { s with other := none } p) k c fl r (fun p i c => ?_) u
      (h.mono H (fun p i => ?_) le_rfl)).bind fun r z h => .pure (done h fun _ => id)
    · rcases i with i | ⟨b, e', i⟩ | ⟨_, _, e', -⟩
      · exact o p i (List.mem_append_right _ (List.mem_cons_of_mem _ c))
      · refine (List.nodup_append.1 nd).2.2 p.1 ?_ p.1 (List.mem_cons_of_mem _ c) rfl
        rw [show s.offer = some b from e']; exact i.elim nsOf.num csOf.num
      · cases e'
    · rcases i with (i | i | ⟨_, _, e', -⟩) | i
      · exact .inl i
      · exact .inr (.inl i)
      · cases e'
      · exact .inr (.inr ⟨k, _, e, .inl i⟩)
end Rime.Sess.Pair
