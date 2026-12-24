import Graupel.Moves.Quantum.Proof.WalkPointKeep
/-! # Each call but those that send or open a capsule keeps the relation -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct)
open Graupel.Reshare.Moves.Rare (Sealed Paired more marks aim)
variable {E : Evaluator} {L : Line} {kem : Kem} {n : L.Place → ℕ} (F : Prims E L kem.CT) {σ : Seeded kem} (z : (box L σ n).Coins)
  (back : Bool) (ρ : Room L) {s s' : St kem n} {b : Seat L} {ek : Seat L → kem.EK} (G : (w : Spot L kem.CT ⊕ Pt kem) → Both L kem w)

/-- The host with real keys. -/
abbrev real := slotted F (stage back) (call (R := Spot.Ans)) fun e : Slot L n => pure (z.2 e)
/-- The call gives one reply and keeps the relation, or it decides the win. -/
def Next (x : Hatch L kem) (s s' : St kem n) : Prop :=
  let r := eval (pull G) (booked F (real F z back) x s); let r' := eval (ans σ G z) (booked F (shells (shown σ z) back F) x s')
  r.1 = r'.1 ∧ Tied σ z back (ρ.next x) r.2 r'.2 ∨ Ends F back r.2.2 r'.2.2
variable {z back ρ} (d : Distinct (shown σ z)) (a : Tied σ z back ρ s s')
theorem next_le (x : Hatch L kem) : ρ.C ⊆ (ρ.next x).C ∧ ∀ d, (ρ.next x).cap d ≤ ρ.cap d := by
  rcases x with x | x
  · exact ⟨by cases x <;> first | exact List.Subset.refl _ | exact List.subset_cons_self .., fun _ => Nat.sub_le ..⟩
  · exact ⟨List.Subset.refl _, fun _ => le_rfl⟩
include a
theorem Tied.close {x : Door L kem} {y t t' g g'} (e : eval (pull G) (real F z back (.inl x) s.1) = (y, t))
    (e' : eval (ans σ G z) (shells (shown σ z) back F (.inl x) s'.1) = (y, t')) (l : t.v.log = g ++ s.1.v.log) (l' : t'.v.log = g' ++ s'.1.v.log)
    (c : Tied σ z back (ρ.next (.inl x)) (t, g.map .event ++ (warned s.2 s.1.v x ++ s.2)) (t', g'.map .event ++ (warned s'.2 s'.1.v x ++ s'.2))) :
    Next F z back ρ G (.inl x) s s' := by
  simp only [Next, booked, eval_map, e, e', ledger_eq F l, ledger_eq F l']
  exact .inl ⟨trivial, c.note F a.like c.like x y⟩
theorem Tied.next (x : Hatch L kem) : Tied σ z back (ρ.next x) s s' := a.room (next_le x).1 (next_le x).2
theorem Tied.join (rid m) : Next F z back ρ G (.inl (.join rid m)) s s' :=
  a.close F G (g := []) (g' := []) rfl rfl rfl rfl ((a.next _).swap
    { a.like with inner := by simp only [Vault.join, a.like.inner] } ⟨rfl, rfl, rfl⟩ rfl a.dk a.links a.sent)
theorem Tied.pick (keys) : Next F z back ρ G (.inl (.pick keys)) s s' := by
  have e (i) : picked (· ∈ s.1.v.fallen) keys i (s.1.v.start i) =
      { picked (· ∈ s'.1.v.fallen) keys i (s'.1.v.start i) with dk := (s.1.v.start i).dk } := by
    rw [a.like.fallen]; conv_lhs => rw [a.like.start i]
    rfl
  refine a.close F G (g := []) (g' := []) rfl rfl rfl rfl ((a.next _).swap { a.like with start := e, ring := fun i => ?_ } ⟨rfl, rfl, rfl⟩ rfl
    (fun i => ⟨(a.dk i).2.1, (a.dk i).2⟩) a.links fun i r k c key _ u => ?_)
  · dsimp only; rw [e i]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  · cases (congrFun₂ (a.dk i).2.2 r k).symm.trans u
theorem Tied.simple {x} (o : Simple x) : Next F z back ρ G (.inl (.key b ek x)) s s' := by
  obtain ⟨p, i, e⟩ := store_simple F b.2 o (s.1.v.ring b)
  obtain ⟨r, g, last, c, c', t⟩ := (a.warn (.key b ek x)).only G (b := b) (ek := ek) i (.coinKey 0 0)
  obtain ⟨q, f, qp, qe⟩ : ∃ (q : List (Event L kem.CT)) (f : _ → _), (∀ e ∈ q, ∃ y, e = .recorded y) ∧ ∀ v : Vault L kem, v.after (more v g) b { v.ring b with held := r.2 } x =
      { more v (q ++ g) with ring := update v.ring b { v.ring b with held := r.2 }, origin := f v.origin } := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, rid, handle, share, N⟩ <;> first | exact o.elim | exact ⟨[], id, nofun, fun _ => rfl⟩ | skip
    exact ⟨[.recorded (.record share fun j => if j.val < N then some (if j = b.2 then 0 else r.2 j) else none)],
      (update · b (some (rid, handle, N))), fun _ m => ⟨_, List.mem_singleton.1 m⟩, fun _ => rfl⟩
  have no {e} (m : e ∈ q) (h : ∀ y, e ≠ .recorded y) : False := let ⟨y, u⟩ := qp e m; h y u
  have t' := (t.same (g := q) (fun e m h k y u => by
    obtain ⟨e, m', rfl⟩ := List.mem_map.1 m; obtain ⟨_, rfl⟩ := qp e m'; exact (u.elim id nofun).elim)
    (fun _ _ _ _ _ m => no m nofun) fun _ _ _ m => no m nofun).next (.inl (.key b ek x))
  rw [grow_grow, grow_grow] at t'
  have ring {β} (w : Vault L kem) (φ : Ring kem → β) (h : φ { w.ring b with held := r.2 } = φ (w.ring b)) (i) :
      φ (update w.ring b { w.ring b with held := r.2 } i) = φ (w.ring i) := by
    by_cases u : i = b
    · rw [u, update_self, h]
    · rw [update_of_ne u]
  refine a.close F G (y := r.1) (g := q ++ g) (g' := q ++ g)
    (t := { s.1 with v := s.1.v.after (more s.1.v g) b { s.1.v.ring b with held := r.2 } x })
    (t' := { s'.1 with v := s'.1.v.after (more s'.1.v g) b { s'.1.v.ring b with held := r.2 } x }) ?_ ?_ ?_ ?_ ?_
  · have : real F z back (.inl (.key b ek x)) s.1 = (fun y => (y.1, { s.1 with v := y.2 })) <$> stores F (left z back s.1) (.key b ek x) s.1.v := by
      cases x <;> first | exact o.elim | rfl
    rw [this, stores, e _ rfl rfl rfl, serve_map, eval_map, eval_map, eval_map, c]; rfl
  · rw [shells, e _ (a.like.ring b).1 (a.like.ring b).2.1 (a.like.ring b).2.2.1, serve_map, eval_map, eval_map, c']; rfl
  · rw [qe]; rfl
  · rw [qe]; rfl
  rw [qe, qe]
  refine t'.swap { t'.like with origin := congrArg f a.like.origin, ring := fun i => ?_ } ⟨rfl, rfl, rfl⟩ rfl
    (fun i => ⟨(ring _ (·.dk) rfl i).trans (a.dk i).1, (a.dk i).2⟩) a.links fun i r k c key key' u u' =>
      a.sent i r k c key key' ((ring _ (·.sent r k) rfl i).symm.trans u) ((ring _ (·.sent r k) rfl i).symm.trans u')
  by_cases u : i = b
  · subst u; simp only [more, update_self]; exact ⟨(a.like.ring i).1, trivial, (a.like.ring i).2.2⟩
  · simp only [more, update_of_ne u]; exact a.like.ring i
omit a in
theorem eval_coins {Z : Type} {R : Z → Type} (g : (z : Z) → R z) (coin : Slot L n → Prog Z R Key) (h : ∀ e, eval g (coin e) = z.2 e)
    (l : List (Slot L n × Seat L × PrfIn kem.CT)) (c : Slot L n → Option Key) :
    eval g (l.foldlM (fun (c : Slot L n → Option Key) y => if y.1.1 = b ∨ y.2.1 = b then
      (fun (u : Key) => update c y.1 (some u)) <$> coin y.1 else pure c) c) =
    fun e => if ∃ y ∈ l, y.1 = e ∧ (y.1.1 = b ∨ y.2.1 = b) then some (z.2 e) else c e := by
  induction l generalizing c with
  | nil => simp
  | cons y l ih =>
    rw [List.foldlM_cons, eval_bind, ih]
    funext e
    by_cases u : ∃ y ∈ l, y.1 = e ∧ (y.1.1 = b ∨ y.2.1 = b)
    · rw [if_pos u, if_pos (u.imp fun _ i => ⟨List.mem_cons_of_mem _ i.1, i.2⟩)]
    simp only [List.mem_cons, exists_eq_or_imp, u, if_false, or_false]
    by_cases v : y.1.1 = b ∨ y.2.1 = b
    · by_cases w : y.1 = e
      · subst w; simp [v, h]
      · simp [v, w, Ne.symm w]
    · simp [v]
theorem Tied.fall (share) : Next F z back ρ G (.inl (.fall b share)) s s' := by
  let c e := if ∃ y ∈ s.1.used, y.1 = e ∧ (y.1.1 = b ∨ y.2.1 = b) then some (z.2 e) else s.1.coins e
  let g : List (Event L kem.CT) := (s.1.v.origin b).elim [] fun o =>
    [.used (.hk b) (s.1.v.ring b).hk (.coinKey o.2.1 (record F b.2 share o.2.2 (s.1.v.ring b).held)) true]
  have mem {e} (m : e ∈ g) : ∃ k x y, e = .used (.hk b) k (.coinKey x y) true := by
    simp only [g] at m; cases u : s.1.v.origin b <;> simp only [u, Option.elim, List.mem_singleton, List.not_mem_nil] at m; exact ⟨_, _, _, m⟩
  have t := a.same (g := g) (fun e m h k y u => by
    obtain ⟨e, m', rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, _, rfl⟩ := mem m'; obtain ⟨rfl, -, rfl⟩ := Rare.uses_used u; exact .rfl)
    (fun _ _ _ _ _ m => by obtain ⟨_, _, _, ⟨⟩⟩ := mem m) fun _ _ _ m => by obtain ⟨_, _, _, ⟨⟩⟩ := mem m
  refine a.close F G (y := s.1.v.start b) (g := g) (g' := g)
    (t := { s.1 with v := { more s.1.v g with fallen := insert b s.1.v.fallen }, coins := c })
    (t' := { s'.1 with v := { more s'.1.v g with fallen := insert b s'.1.v.fallen }, coins := c }) ?_ ?_ rfl rfl
    { t with
      like := { t.like with fallen := congrArg (insert b) a.like.fallen }
      coins := rfl
      fallen := fun i m => (mem_insert.1 m).elim (fun u => u ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (a.fallen i m)
      cap := (t.next (.inl (.fall b share))).cap
      slots := fun y m => ⟨(t.slots y m).1, (t.slots y m).2.1, ?_, (t.slots y m).2.2.2⟩
      coin := fun e u i => ?_ }
  · simp only [real, slotted, eval_bind, eval_map]
    rw [eval_coins (z := z) _ (fun e => pure (z.2 e)) fun _ => rfl]
    simp only [stores, g]; cases s.1.v.origin b <;> rfl
  · simp only [shells, eval_bind, eval_map]
    erw [eval_coins (z := z) (ans σ G z) (fun e => call (Box.Call.sender e)) fun _ => rfl]
    rw [a.like.start b, (a.dk b).2.1, a.used, a.coins]
    simp only [stores, g, a.like.origin, (a.like.ring b).1, (a.like.ring b).2.1]; cases s.1.v.origin b <;> rfl
  · have : (∃ y' ∈ s.1.used, y'.1 = y.1 ∧ (y'.1.1 = b ∨ y'.2.1 = b)) ↔ y.1.1 = b ∨ y.2.1 = b :=
      ⟨fun ⟨y', m', u, v⟩ => by rwa [← (a.slots y' m').2.1, u, (a.slots y m).2.1] at v, fun v => ⟨y, m, rfl, v⟩⟩
    have h := (a.slots y m).2.2.1
    simp only [c, this, Vault.Hidden, nameOf, Label.ends, mem_insert, not_or] at h ⊢
    split_ifs with v
    · exact iff_of_false nofun fun i => v.elim i.2.1 i.1.1
    · exact h.trans ⟨fun i => ⟨⟨fun u => v (.inr u), i.1⟩, fun u => v (.inl u), i.2⟩, fun i => ⟨i.1.2, i.2.2⟩⟩
  · simp only [c] at i
    split_ifs at i with v
    exacts [⟨(Option.some.inj i).symm, v.imp fun _ j => ⟨j.1, j.2.1⟩⟩, a.coin e u i]
include d
theorem Tied.look (x) : Next F z back ρ G (.inr x) s s' := by
  simp only [Next, booked, real, slotted, shells, eval_map, peek_eq]
  exact .inl ⟨a.seen_value G d x.1 x.2, a⟩
theorem Tied.ask (k x) : Next F z back ρ G (.inl (.ask k x)) s s' :=
  a.close F G (g := [.asked k x]) (g' := [.asked k x]) (t := (grow s [.asked k x]).1) (t' := (grow s' [.asked k x]).1)
    (by simp only [real, slotted, stores, ask_eq, eval_map]; rfl)
    (by simp only [shells, stores, ask_eq, eval_map, ← a.seen_value G d k x]; rfl) rfl rfl
    ((a.next _).same (fun _ m _ _ _ u => by cases List.mem_singleton.1 m; exact (u.elim id nofun).elim) (by simp) (by simp))
end Graupel.Reshare.Moves.Steady.Walk
