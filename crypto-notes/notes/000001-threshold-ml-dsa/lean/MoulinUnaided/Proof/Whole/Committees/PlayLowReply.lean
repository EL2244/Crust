import MoulinUnaided.Proof.Whole.Channels.LateWitReply
import MoulinUnaided.Proof.Whole.Committees.PlayLowStep
open MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high Run walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {X : Board k} {z : (W G).K.σ}
  (g : Good k ρ₀ dr sl) {c : ℕ} {j : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

variable {giv giv' : Engine.Dealt} {m : Sent (E G)} {k' : Got (E G) → PartyProg (E G) (Option (Kept (E G)))} {r' : Halt G} {b : Common (E G)}
  {held : Fin 192 → Cell → Fp} {a : Engine.Run (E G)} {uc : MoulinUnaided.Whole.LatticeCommit.Notes (E G)} {w : World (E G)}
variable (B : Glob k ρ₀ K dr sl X (read k ρ₀ cs b :: cs)) (hc : (seatsOf ρ₀)[c]? = some j) (P : Pos k ρ₀ sl X cs giv j (.inr (m, k')) c)
  (one' : waits r' = some .one ↔ cs = []) (last : cs.length + 1 = 21 ↔ r'.isLeft)
  (A : Acted (ρ₀ := ρ₀) K OK OG s X z c j cs giv' r' (read k ρ₀ cs b) held a uc w)
include g B hc P one' last A
theorem finish {b' : MoulinUnaided.Whole.DigestLayer.Book (E G) (Item G)} {u' v' sh} (b1 : b'.runs = X.b.runs ∧ b'.gates = X.b.gates ∧ b'.names = X.b.names ∧ b'.listed = [])
      (b2 : b'.held = hold k ρ₀ (read k ρ₀ cs b :: cs) :: X.b.held)
      (b3 : b'.sent = (sends (read k ρ₀ cs b :: cs).length r').toList.map (fun e => ⟨j, .inl e, hold k ρ₀ (read k ρ₀ cs b :: cs), opened r'⟩) ++ X.b.sent)
      (b4 : b'.rid = Function.update X.b.rid c (some (rid k ρ₀))) (b5 : X.b.met ⊆ b'.met ∧ (cs ≠ [] → c ∈ b'.met))
      (u1 : u'.rid = Function.update X.u.rid c (some (rid k ρ₀)) ∧ u'.out = X.u.out ∧ u'.own = X.u.own)
      (u5 : (∀ w ≠ (.inl (rid k ρ₀), j), u'.rings w = X.u.rings w) ∧ u'.used = X.u.used ∧ (u'.rings (.inl (rid k ρ₀), j)).isSome) (u3 : v'.lost = X.v.lost ∧ X.v.keys <+: v'.keys)
      (u4 : MoulinUnaided.Whole.Pairwise.Holds u' v' (rid k ρ₀) j (· ∈ Others ρ₀ j) (key k ρ₀ dr sl j))
      (ec : Path.Echoes (k.A.through k.f) ⟨c, j, task ρ₀, .other⟩ (key k ρ₀ dr sl j) (rid k ρ₀)
        ((MoulinUnaided.Whole.DigestLayer.sight (I := Start G) k.A (stack k idle)).sealed (b', st s K uc w z))
        ((sends (read k ρ₀ cs b :: cs).length r').elim .nothing fun e => .echo (.inl e) (chain k ρ₀ (read k ρ₀ cs b :: cs)) (opened r')) sh) :
    Moved ρ₀ K dr sl X c j giv' r' (read k ρ₀ cs b :: cs) (some ((some (.inl (((sentOf r').body,
      fun i => if i ∈ (task (G := G) ρ₀).new ∩ G.C then (sentOf r').dealing (some i) else 0), opened r')), b'), sh)) ⟨u', b', uc, w, v'⟩ := by
  have ho := seat_old hc
  have u2 (i) (hi : i ≠ j) : u'.rings (.inl (rid k ρ₀), i) = X.u.rings (.inl (rid k ρ₀), i) := u5.1 _ fun e => hi (congrArg Prod.snd e)
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := read k ρ₀ cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  let X' : Board k := ⟨u', b', uc, w, v'⟩
  have G' : Glob k ρ₀ K dr sl X' d := ⟨by simp [X', w1, B.len], w2, fun x hx => B.kept x (c1 x hx), c2 ▸ B.made, b1.1.trans B.runs,
    ⟨b1.2.1.trans B.bare.1, b1.2.2.1.trans B.bare.2.1, b1.2.2.2⟩, fun x hx => (List.mem_cons.1 (b2 ▸ hx)).elim
      (fun e => ⟨d, List.suffix_rfl, e⟩) (B.held x), fun x hx => (List.mem_append.1 (b3 ▸ hx)).elim
      (fun h => let ⟨_, _, e⟩ := List.mem_map.1 h; ⟨d, List.suffix_rfl, e ▸ rfl⟩) (B.sent x), ⟨u1.2.1.trans B.out.1, u3.1.trans B.out.2⟩,
    fun c' i hi hr => by
      by_cases e : c' = c
      · subst e; obtain rfl := Option.some.inj (hc.symm.trans hi); exact u4
      intro i' hi'
      have q := B.keys c' i hi (by simpa [X', u1.1, Function.update_of_ne e] using hr) i' hi'
      have ek : u'.key (.inl (rid k ρ₀)) i i' = X.u.key (.inl (rid k ρ₀)) i i' := by
        rw [Notes.key, u2 i (Enter.seat_ne hc hi e), Notes.key]
      obtain ⟨t, et⟩ := u3.2
      exact ⟨ek ▸ q.1.trans_le u3.2.length_le, by
        simp only [X', ek, Vault.key, ← et, List.getD_append _ _ _ _ q.1]; exact q.2⟩,
    ⟨fun c' l => by simpa [X', b4, u1.1, Function.update_of_ne (show c' ≠ c by omega)] using B.extra.high c' l,
      fun w i ne => (u5.1 _ fun e => ne (congrArg Prod.fst e)).trans (B.extra.rings w i ne), fun c' i hi hr => by
        by_cases e : c' = c
        · subst e; obtain rfl := Option.some.inj (hc.symm.trans hi); exact u5.2.2
        · exact (congrArg _ (u2 i (Enter.seat_ne hc hi e))).trans
            (B.extra.ring c' i hi (by simpa [X', u1.1, Function.update_of_ne e] using hr)),
      fun a i h => (congrFun (congrFun u5.2.1 a) i).trans (B.extra.used a i h), (congrArg _ c2).trans B.extra.made,
      fun x hx => (List.mem_append.1 (c3 ▸ hx)).elim (fun h => let ⟨_, _, e⟩ := List.mem_map.1 h; e ▸ rfl) (B.extra.sent x),
      fun x hx => B.extra.kept x (c1 x hx)⟩⟩
  have M' : Mark k ρ₀ X' d j r' := ⟨fun e he => t2 e (by
      unfold sends at he
      split at he
      · next h => exact .inl ⟨last.1 h, (Option.some.inj he).symm⟩
      · exact .inr he), fun e he => by simp [X', c3, Option.mem_def.1 he, d],
    fun e he => by simp [X', b3, Option.mem_def.1 he]⟩
  refine ⟨G', ⟨fun c' ne => ⟨by simp [X', w1, List.getElem?_set_ne ne.symm], by simp [X', b4, Function.update_of_ne ne],
      by simp [X', u1.1, Function.update_of_ne ne], congrFun u1.2.2 c'⟩, b5.1, u2, t1, ?_, fun x hx => b3 ▸ List.mem_append_right _ hx⟩,
    ⟨⟨a, run', a1, a2, a3, a4⟩, by simp [X', b4, u1.1, d], fun l => b5.2 fun e => by simp [d, e] at l, nofun, fun x hx e => ?_⟩, M',
    ⟨rfl, rfl, nofun, fun e he i hi _ => ?_, fun he _ i hi => ?_⟩⟩
  · rcases hw' : waits r' with _ | e
    exacts [.inl (by simp [X', c3, hw']), .inr ⟨e, (task ρ₀, d), rfl, by simp [X', c3, hw', d]⟩]
  · rcases List.mem_append.1 (c3 ▸ hx) with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact le_rfl
    · exact (P.fresh x h e).trans (Nat.le_succ _)
  · exact (ec _ _ _ (by rw [Option.mem_def.1 he]; rfl)).1 i ((all_old e).2.1 ▸ hi)
  · have hs : sends d.length r' = some .one := by rw [sends, if_neg (by simp [d, one'.1 he]), he]
    rw [← G'.sealed List.suffix_rfl M' hs z s]
    exact (ec _ _ _ (by rw [hs]; rfl)).2 i (mem_erase.2 ⟨(mem_erase.1 hi).1, mem_sdiff.2
      ⟨mem_all.1 (mem_erase.1 hi).2, disjoint_left.1 g.honest (mem_erase.1 hi).2⟩⟩) rfl ho
variable (M : ∀ i ∈ (task (G := G) ρ₀).old, Mark k ρ₀ X cs i (r i) ∧ Told k ρ₀ K dr sl cs i (r i) (y i))
include M
theorem play_first (h0 : cs = []) : ∃ y' X', Plays K dr OK OG s z (go (.reply c b 0 held) (passed y j)) X y' X' ∧
    Moved ρ₀ K dr sl X c j giv' r' (read k ρ₀ cs b :: cs) y' X' := by
  have A₀ := A
  have ho := seat_old hc
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := read k ρ₀ cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  have v0 {v : View (E G) (Item G)} (e : v.runs = seenOf X.w) :
      X.b.sees v c = some (began k ρ₀ j, (task ρ₀, cs), m.echo) := B.sees hc (by rw [e, seen_of ha₀, e1, e2]; rfl)
  have v1 {v : View (E G) (Item G)} (e : v.runs = seenOf w) : X.b.sees v c = some (began k ρ₀ j, (task ρ₀, d), waits r') :=
    B.sees hc (by rw [e, seen_of (X := { X with w := w }) run', a1, a2])
  have dec (i : Decidable (j ∈ (task (G := G) ρ₀).old)) : @decide _ i = true := decide_eq_true ho
  have deed (v : View (E G) (Item G)) (e : v.runs = seenOf X.w) :
      X.b.deed k.A (stack k idle) k.nb v 0 (.reply c b 0 held) = some (.reply c (read k ρ₀ cs b) held 0) := by
    rw [Book.deed, v0 e, Option.map_some, B.rewrite]
  have ech := echoed_eq (k := k) (cs := d) ho r'
  have w1 := one'.2 h0
  have hs : sends d.length r' = some .one := by rw [sends, if_neg (by simp [d, h0]), w1]
  have D := MoulinUnaided.Engine.Witness.Walk.below (A := k.A) (nb := k.nb) (b := X.b) (x := .reply c b 0 held)
    (a := ⟨c, j, task ρ₀, .first (rid k ρ₀) (.inl (rid k ρ₀).1.roster)⟩) (done := .echo (.inl .one) (chain k ρ₀ d) (opened r'))
    (b' := (X.b.first k.A (stack k idle) c (began k ρ₀ j) 0 (task ρ₀, d) (opened r')).2) (looks (OK := OK))
    (fun v e => by rw [Book.aim, v0 e, Option.map_some]; dsimp only; erw [if_pos h0, if_neg (show ¬ Reshares (task (G := G) ρ₀) from nofun)]; rfl) deed act fun v v' e e' => by
      simp only [Book.note, v0 e, v1 e', Option.bind_some, ech, hs, h0, P.rid.1, if_true]
      rw [if_pos ⟨trivial, rfl, trivial, List.cons_ne_nil _ _⟩]
      simp only [Book.first, Book.echo, began, Option.getD_some]
      erw [dec]
      rfl
  obtain ⟨sh, u', v', p, q1, q2, q3, q4, q5, q6, q7, q8⟩ := Path.firsts' (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (e := passed y j) (u := X.u) (v := X.v) (sl := sl j) D (g.lt hc) (by simp [B.out.1]) rfl
    ⟨_, _, _, rfl⟩ (P.own h0).1 (P.own h0).2 fun i hi => by
      have hi := (keyed_iff ho).1 hi
      rw [show (passed y j).ct i = _ from ((M i (mem_all.1 (mem_erase.1 hi).2)).2.first h0).2 j
        (mem_erase.2 ⟨(mem_erase.1 hi).1.symm, mem_all.2 ho⟩)]
      exact (g.ct _).1
  have ek (i) (hi : i ∈ Others ρ₀ j) : MoulinUnaided.Whole.Pairwise.paired k.K (k.A.through k.f) dr (sl j i) (.inl (rid k ρ₀).1.roster) ((passed y j).ct i) =
      key k ρ₀ dr sl j i := congrArg _ (((M i (mem_all.1 (mem_erase.1 hi).2)).2.first h0).2 j
    (mem_erase.2 ⟨(mem_erase.1 hi).1.symm, mem_all.2 ho⟩))
  refine ⟨_, ⟨u', _, uc, w, v'⟩, Under.call (walk_keyed p), finish (sh := sh) g B hc P one' last A₀ ⟨rfl, rfl, rfl, ?_⟩ (by simp only [Book.first, Book.echo, began]; erw [dec]; rfl)
    (by simp only [Book.first, Book.echo, began]; erw [dec, hs]; rfl) rfl ⟨fun _ => id, fun h => absurd h0 h⟩ ⟨q5, q6, q7⟩
    q8 ⟨q1, q2⟩ (fun i hi => ek i hi ▸ q3 i hi) fun n d' x e => ?_⟩
  · simp only [Book.first, Book.echo, B.bare.2.2, List.append_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun i hi => by simp [B.write hi]
  · erw [hs] at e
    have := q4 n d' x e
    exact ⟨fun i hi => ek i (by cases e; exact hi) ▸ this.1 i hi, fun i hi h1 h2 =>
      ek i (erase_subset_erase _ (sdiff_subset.trans subset_union_right) hi) ▸ this.2 i hi h1 h2⟩
theorem play_later (h0 : cs ≠ []) (hw : ∀ i ∈ (task (G := G) ρ₀).old, waits (r i) = m.echo) (lt : cs.length < 21)
    (one : m.echo = some .one ↔ cs.length = 1) (hb : b.aux = fun i => aux (y i))
    (rids : cs ≠ [] → ∀ c (j : MoulinUnaided.Box.Party G), (seatsOf ρ₀)[c]? = some j → X.u.rid c ≠ none) :
    ∃ y' X', Plays K dr OK OG s z (go (.reply c b 0 held) (passed y j)) X y' X' ∧
      Moved ρ₀ K dr sl X c j giv' r' (read k ρ₀ cs b :: cs) y' X' := by
  have A₀ := A
  have snd (i) (hi : i ∈ (task (G := G) ρ₀).old) : sends cs.length (r i) = m.echo := by rw [sends, if_neg lt.ne, hw i hi]
  have ho := seat_old hc
  obtain ⟨act, a1, a2, a3, a4, w1, w2, c1, c2, t1, t2, c3⟩ := A
  set d := read k ρ₀ cs b :: cs
  obtain ⟨a₀, ha₀, e1, e2, -⟩ := P.run
  have run' : w.runs[c]? = some (landed a r') := by rw [w1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha₀).1]
  have v0 {v : View (E G) (Item G)} (e : v.runs = seenOf X.w) :
      X.b.sees v c = some (began k ρ₀ j, (task ρ₀, cs), m.echo) := B.sees hc (by rw [e, seen_of ha₀, e1, e2]; rfl)
  have v1 {v : View (E G) (Item G)} (e : v.runs = seenOf w) : X.b.sees v c = some (began k ρ₀ j, (task ρ₀, d), waits r') :=
    B.sees hc (by rw [e, seen_of (X := { X with w := w }) run', a1, a2])
  have dec (i : Decidable (j ∈ (task (G := G) ρ₀).old)) : @decide _ i = true := decide_eq_true ho
  have deed (v : View (E G) (Item G)) (e : v.runs = seenOf X.w) :
      X.b.deed k.A (stack k idle) k.nb v 0 (.reply c b 0 held) = some (.reply c (read k ρ₀ cs b) held 0) := by
    rw [Book.deed, v0 e, Option.map_some, B.rewrite]
  have ech := echoed_eq (k := k) (cs := d) ho r'
  have r1 : X.b.rid c = some (rid k ρ₀) := P.rid.1.trans (if_neg h0)
  have r2 : X.u.rid c = some (rid k ρ₀) := P.rid.2.trans (if_neg h0)
  have pos : 0 < cs.length := List.length_pos_iff.2 h0
  have met : m.echo = some .one ∨ c ∈ X.b.met := (Nat.eq_or_lt_of_le pos).imp (fun e => one.2 e.symm) P.met
  let b₁ : MoulinUnaided.Whole.DigestLayer.Book (E G) (Item G) := { X.b with met := if m.echo = some .one then c :: X.b.met else X.b.met }
  have met₁ : c ∈ b₁.met := by unfold b₁; dsimp only; split; exacts [List.mem_cons_self .., met.resolve_left ‹_›]
  have keep : (sends d.length r').filter (fun n => n ≠ .one ∧ c ∈ b₁.met) = sends d.length r' :=
    filter_self fun n hn => decide_eq_true ⟨fun e => by
      subst e
      unfold sends at hn
      split at hn
      · cases hn
      · exact h0 (one'.1 hn), met₁⟩
  let N := Book.next k.A (stack k idle) b₁ c j (sends d.length r') (hold k ρ₀ d) (opened r')
  have D := MoulinUnaided.Engine.Witness.Walk.below (A := k.A) (nb := k.nb) (b := X.b) (x := .reply c b 0 held)
    (a := ⟨c, j, task ρ₀, m.echo.elim .other fun e => .test (.inl e) (chain k ρ₀ cs) fun i => if i ∈ e.pieces (task ρ₀) then b.aux i else []⟩)
    (done := N.1) (b' := N.2) (looks (OK := OK)) (fun v e => by
      rw [Book.aim, v0 e, Option.map_some]
      dsimp only
      erw [if_neg h0]
      rcases he : m.echo with _ | n
      · rfl
      · simp only [Option.filter, decide_eq_true (met.imp (fun h => Option.some.inj (he.symm.trans h)) id), if_true, r1, began]
        erw [dec]
        rfl) deed act fun v v' e e' => by
      simp only [Book.note, v0 e, v1 e', Option.bind_some, ech, h0, r1, if_false, Option.map_some, Option.getD_some]
      simp only [began]
      erw [dec]
      rfl
  have eN : N = ((sends d.length r').elim .nothing fun e => .echo (.inl e) (chain k ρ₀ d) (opened r'), { b₁ with
      sent := (sends d.length r').toList.map (fun e => ⟨j, .inl e, hold k ρ₀ d, opened r'⟩) ++ X.b.sent
      held := hold k ρ₀ d :: X.b.held }) := by
    unfold N Book.next
    rw [keep]
    cases sends d.length r' <;> rfl
  rw [eN] at D
  have all (a) (ha : a ∈ (task (G := G) ρ₀).old ∪ (task (G := G) ρ₀).new) :=
    (Enter.place_of ha).elim fun c' h => B.keys c' a h (rids h0 c' a h)
  have hs : (⟨c, j, task ρ₀, m.echo.elim .other fun e => .test (.inl e) (chain k ρ₀ cs) fun i =>
      if i ∈ e.pieces (task ρ₀) then b.aux i else []⟩ : Aim (E G) (T G)).step = .other ∨ ∃ e, m.echo = some e := by
    cases m.echo; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  obtain ⟨sh, v', p, q1, q2, q3⟩ := Path.passes (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K)
    (f := k.A.through k.f) (k := dr) (e := passed y j) (u := X.u) (v := X.v) D (g.lt hc) (by simp [B.out.1]) g.honest r2 g.sym all
    (mem_all.2 ho) (hs.imp id fun ⟨n, he⟩ => ⟨.inl n, chain k ρ₀ cs, fun i => if i ∈ n.pieces (task ρ₀) then b.aux i else [],
      by rw [he]; rfl, relayed B (List.suffix_cons _ _) M ho (fun i hi => (snd i hi).trans he) (fun i hi => by
        rw [if_pos ((all_old n).2.2 ▸ hi), hb]; exact (M i hi).2.aux.trans (if_neg h0)) h0 fun _ => lt.ne⟩)
    (by cases sends d.length r'; exacts [.inl rfl, .inr ⟨_, _, _, rfl⟩])
  refine ⟨_, ⟨X.u, _, uc, w, v'⟩, Under.call (walk_keyed p), finish (sh := sh) g B hc P one' last A₀ ⟨rfl, rfl, rfl, B.bare.2.2⟩ rfl rfl (Function.update_eq_self_iff.2 r1.symm).symm
    ⟨fun x hx => ?_, fun _ => met₁⟩ ⟨(Function.update_eq_self_iff.2 r2.symm).symm, rfl, rfl⟩
    ⟨fun _ _ => rfl, rfl, B.extra.ring c j hc (by simp [r2])⟩ ⟨q2, q1 ▸ List.prefix_rfl⟩
    (fun i hi => ⟨q1 ▸ (all j (mem_all.2 ho) i hi).1, Eq.trans (by rw [Vault.key, q1]; rfl) (all j (mem_all.2 ho) i hi).2⟩) q3⟩
  unfold b₁; dsimp only; split
  exacts [List.mem_cons_of_mem _ hx, hx]
omit A in
theorem play_reply {v} (hw : ∀ i ∈ (task (G := G) ρ₀).old, waits (r i) = m.echo) (lt : cs.length < 21)
    (one : m.echo = some .one ↔ cs.length = 1) (nil : cs = [] → m.echo = none) (hb : b.aux = fun i => aux (y i))
    (first : cs ≠ [] → ∀ i ∈ (task (G := G) ρ₀).old, cs.getLast?.elim [] (·.aux i) = listing (K i) 0)
    (rids : cs ≠ [] → ∀ c (j : MoulinUnaided.Box.Party G), (seatsOf ρ₀)[c]? = some j → X.u.rid c ≠ none) (hO : ∀ e ∈ m.echo, ∀ a, OG (a, e, 0) = v)
    (hg : giv' = if m.echo = some .one then ∑ i ∈ (task (G := G) ρ₀).old, (sentOf (r i)).dealing (some j) else giv)
    (hk : ∀ x, (∀ e ∈ m.echo, x = v.1) → Enter.Hops (k' ⟨(read k ρ₀ cs b).body, held, giv', x,
      if m.echo = some .four then v.2 else 0, none⟩) r') (hne : r' ≠ .inl none) :
    ∃ y' X', Plays K dr OK OG s z (go (.reply c b 0 held) (passed y j)) X y' X' ∧
      Moved ρ₀ K dr sl X c j giv' r' (read k ρ₀ cs b :: cs) y' X' := by
  have ho := seat_old hc
  have snd (i) (hi : i ∈ (task (G := G) ρ₀).old) : sends cs.length (r i) = m.echo := by rw [sends, if_neg lt.ne, hw i hi]
  obtain ⟨a, uc, w, A⟩ := act_reply (OK := OK) (OG := OG) (s := s) (z := z) g B hc P
    (r := r) (v := v) (fun e he i hi => have ne : cs ≠ [] := fun h => by simp [nil h] at he
      ⟨(M i hi).1.tag e (snd i hi ▸ he), (M i hi).1.com e (hw i hi ▸ he),
        by simp [read, hb, (M i hi).2.aux, ne, opened, hw i hi, Option.mem_def.1 he], first ne i hi⟩)
    (fun h => ⟨by simp [read, hb, (M j ho).2.aux, h], by simp [read, h]⟩) hO hg hk hne
  by_cases h0 : cs = []
  exacts [play_first g B hc P one' last A M h0, play_later g B hc P one' last A M h0 hw lt one hb rids]
end Moulin.Proof.Late.Wit.Few
