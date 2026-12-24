import Coordinator.SWalk
import Coordinator.SModel
/-! A loss in the joined game is a loss in one of the two games. -/
namespace Threshold.Moulin.Out.S
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang Orc
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {R J : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {RepJ : Option (Case × DisputeCoord) → Store → Prop}
  {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {c : Docket × Octets} {w : World Store} {Ω : Pt → Big} {E : Env} {pad : Orc.Pad}
  {σ : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {L u : Lim}
variable {α β : Type}

def Tot (O : Oracle) (T : Orc α) : Prop := ∃ a, Gives O T a
theorem Tot.bind {T : Orc α} {f : α → Orc β} (h : Tot O T) (k : ∀ a, Tot O (f a)) : Tot O (T.bind f) := let ⟨a, x⟩ := h; let ⟨b, y⟩ := k a; ⟨b, x.bind y⟩
theorem Tot.map {T : Orc α} (h : Tot O T) (f : α → β) : Tot O (T.map f) := h.bind fun _ => ⟨_, rfl⟩
theorem Tot.mapM {f : α → Orc β} (h : ∀ a, Tot O (f a)) : ∀ l : List α, Tot O (l.mapM f)
  | [] => ⟨[], rfl⟩
  | a :: l => by rw [mapM_cons']; exact (h a).bind fun _ => (Tot.mapM h l).map _
theorem mapM_at {f : α → Orc β} : ∀ {l : List α} {m} {n : Nat} {a}, Gives O (l.mapM f) m → l[n]? = some a → ∃ y, m[n]? = some y ∧ Gives O (f a) y
  | [], _, _, _, _, e => nomatch e
  | x :: l, m, n, a, g, e => by
    rw [mapM_cons'] at g
    obtain ⟨y, g1, g2⟩ := Gives.bind_iff.1 g
    obtain ⟨z, g3, rfl⟩ := Gives.bind_iff.1 g2
    cases n with
    | zero => cases e; exact ⟨y, rfl, g1⟩
    | succ n => exact mapM_at (l := l) (n := n) g3 e
theorem tot_hash (d x n) : Tot O (hash d x n) := ⟨_, hash_gives ..⟩
theorem tot_run {τ : Type} (s : Stage τ) (p a b) : Tot O (s.run p a b) := ⟨_, (events_gives ..).map _⟩
theorem run_flag {τ : Type} {s : Stage τ} {p a b r} (g : Gives O (s.run p a b) r) (f : s.flag = true) : r.2.flag = true := by
  rw [g.unique ((events_gives ..).map _)]; simp only [f, Bool.true_or]
theorem tot_hear (p a) : Tot O (hearAt code W w p a) := by
  unfold hearAt answerOn
  split
  · exact ⟨_, (events_gives ..).map _⟩
  · exact ⟨_, rfl⟩
attribute [local irreducible] Threshold.hash hearAt Stage.run
theorem tot_shows (d st) : Tot O (shows code W w d st) :=
  (tot_hash ..).bind fun _ => (tot_hash ..).bind fun _ => (tot_hash ..).bind fun _ => (tot_hear ..).bind fun _ => ⟨_, rfl⟩
attribute [local irreducible] shows
theorem tot_claims (s L i k) : Tot O (claims ask s L i k) := (Tot.mapM (fun _ => tot_run ..) _).map _
theorem tot_sender (i j y) : Tot O (F.atSender code W c w i j y) := ((tot_hear ..).map _).bind fun _ => tot_shows ..
theorem tot_makes (s k i j) : Tot O (makes code ask W c w s k i j) :=
  (tot_run ..).bind fun _ => ((tot_hear ..).map _).bind fun _ => (tot_hear ..).bind fun _ => ⟨_, rfl⟩
attribute [local irreducible] F.atSender makes claims in
theorem look_parts (r) : ∃ y, Gives O (F.look code ask W c w r) y ∧ y.r = r ∧ Gives O (r.2.run ask [F.pi r, F.pj r, F.pk r] []) y.x ∧
    Gives O (F.atSender code W c w (c.1.who (F.pi r)).2 (c.1.who (F.pj r)).2 (y.x.1.take (y.x.1.length - if y.x.1.head? = some 3 then 32 else 0))) y.v ∧
    Gives O ((List.range (min c.1.S.length 128)).mapM (makes code ask W c w r.2 (F.pk r) (F.pi r))) y.m := by
  obtain ⟨x, g1⟩ := tot_run (O := O) r.2 ask [F.pi r, F.pj r, F.pk r] []
  obtain ⟨v, g2⟩ := tot_sender (O := O) (code := code) (W := W) (c := c) (w := w) (c.1.who (F.pi r)).2 (c.1.who (F.pj r)).2
    (x.1.take (x.1.length - if x.1.head? = some 3 then 32 else 0))
  obtain ⟨m, g3⟩ := Tot.mapM (tot_makes (O := O) (code := code) (ask := ask) (W := W) (c := c) (w := w) r.2 (F.pk r) (F.pi r)) (List.range (min c.1.S.length 128))
  obtain ⟨t, g4⟩ := Tot.mapM (fun i => tot_claims (O := O) (ask := ask) r.2 (F.pz c r) i 0) r.2.good
  obtain ⟨a, g5⟩ := Tot.mapM (tot_claims (O := O) (ask := ask) r.2 (F.pz c r) (F.pi r)) [0, 3, 4, 5]
  obtain ⟨e, g6⟩ := Tot.mapM (tot_claims (O := O) (ask := ask) r.2 r.2.good (F.pi r)) [1, 2]
  refine ⟨⟨r, x, x, v, m, t, a, e⟩, ?_, rfl, g1, g2, g3⟩
  unfold F.look
  exact g1.bind (g1.bind (g2.bind (g3.bind (g4.bind (g5.bind (g6.map _))))))
theorem rest_parts (p : Plaint) (s) : ∃ v a no, Gives O (shows code W w p.d p.st) v ∧ Gives O (hearAt code W w (p.d, p.i) p.first) a ∧
    Gives O (restJ code W p w s) (decide (LostJ W p w s v a.1 no), s.phaseCoord.1) := by
  obtain ⟨v, g1⟩ := tot_shows (O := O) (code := code) (W := W) (w := w) p.d p.st
  obtain ⟨a, g2⟩ := tot_hear (O := O) (code := code) (W := W) (w := w) (p.d, p.i) p.first
  obtain ⟨d, g3⟩ := tot_hash (O := O) .cshake (p.rowd W) 64
  obtain ⟨n, g4⟩ := Tot.mapM (O := O) (fun l => tot_hear (code := code) (W := W) (w := w) (p.d, l) (p.ask W d l)) s.good
  exact ⟨v, a, _, g1, g2, g1.bind (g2.bind (g3.bind (g4.map _)))⟩
theorem plaint_parts {p : Plaint} {nm fp x : Bytes} {i j : Nat} (e : p.inp.nat = 5 :: nm ++ [i, j] ++ fp ++ x) (l1 : nm.length = 64) (l2 : fp.length = 64)
    (l3 : x.head? = some 3 → 32 ≤ x.length) : ¬ p.inp.length = 1 ∧ p.i = i ∧ p.j = j ∧
      p.st = 5 :: nm ++ [i, j] ++ fp ++ x.take (x.length - if x.head? = some 3 then 32 else 0) := by
  have l : (5 :: nm ++ [i, j] ++ fp).length = 131 := by simp [l1, l2]
  have n : p.inp.length = 131 + x.length := by rw [← C.rd_len, e, List.length_append, l]
  have k : ∀ y, p.inp.nat[65 + y]? = ([i, j] ++ (fp ++ x))[y]? := fun y => by
    rw [e, List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp [l1])]; simp [l1]
  have h : p.inp.nat[131]? = x.head? := by rw [e, List.getElem?_append_right (by omega), l, List.head?_eq_getElem?]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [Plaint.i, if_neg (by omega), List.getD_eq_getElem?_getD, k 0]; rfl
  · rw [Plaint.j, List.getD_eq_getElem?_getD, k 1]; rfl
  · have q : (if x.head? = some 3 then 32 else 0) ≤ x.length := by split <;> first | exact l3 ‹_› | exact Nat.zero_le _
    rw [Plaint.st, h, n, e]
    generalize (if x.head? = some 3 then 32 else 0) = y at q
    rw [List.take_append, l, List.take_of_length_le (by omega), show 131 + x.length - y - 131 = x.length - y by omega]
theorem settle_at {Q : Store → Prop} {Q' : Plaint → Bool × Bytes → Prop} (h1 : ∀ B, Always O (fun x => IsBytes x.x.1 ∧
      (x.x.1 ≠ [] → F.pj x.r < min c.1.S.length 128 ∧ (x.x.1.head? = some 3 → 32 ≤ x.x.1.length)) ∧ (F.bad W (named c) w x = true → Q x.r.2.phaseCoord))
      ((c.1.play code R W w B).bind (F.look code ask W (named c) w)))
    (h2 : ∀ p B, Always O (fun x => x.1 = true → Q' p x) (coreJ code J W p w B)) (hw : w.flag = false)
    (hon : ∀ p a, (w.input W p .batch 0 a).isSome → Honest W p) {s} (k : Cut code R J ask W O c w s) : Always O (fun x => x.1 = s ∧
      (LostS W c w x → Q (suit s).2.2 ∨ Q' (plaintOf c (suit s).1 (suit s).2.1) (true, s.phaseCoord.1))) (restS code W c w s) := by
  obtain ⟨r, r1⟩ := tot_hear (O := O) (code := code) (W := W) (w := w) (c.1.d, endAt c (suit s).1 0) (c.2.nat.take 64 ++ [endAt c (suit s).1 0, 0])
  obtain ⟨r', r2⟩ := tot_hear (O := O) (code := code) (W := W) (w := w) (c.1.d, endAt c (suit s).1 1) (c.2.nat.take 64 ++ [endAt c (suit s).1 1, 0])
  obtain ⟨e, r3⟩ := tot_hear (O := O) (code := code) (W := W) (w := w) (c.1.d, endAt c (suit s).1 0)
    (c.2.nat.take 64 ++ [endAt c (suit s).1 0, 1] ++ charge c (suit s).1 (suit s).2.1)
  refine .of_gives (r1.bind (r2.bind (r3.map _))) ⟨rfl, fun lost => ?_⟩
  obtain ⟨l, t, g, rfl | ⟨a, z, g1, su, g2⟩⟩ := k
  · obtain ⟨y, y1, y2, y3, -⟩ := look_parts (O := O) (code := code) (ask := ask) (W := W) (c := named c) (w := w) ([], t)
    have q := (at_of (Y.always_at (g []) (h1 _)) y1).2.2 (decide_eq_true (.inl (run_flag y3 (lost.resolve_right fun n => n.1 rfl))))
    rw [y2] at q
    exact .inl q
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := look_parts (O := O) (code := code) (ask := ask) (W := W) (c := named c) (w := w) (a.nat, t)
  obtain ⟨q1, q2, q3⟩ := at_of (Y.always_at (g a.nat) (h1 _)) y1
  cases g1.unique y3
  rw [y2] at q2 q3
  unfold LostS at lost
  dsimp only at lost
  rw [show suit s = (a.nat, y.x.1, t.phaseCoord) by rw [suit, su]; rfl] at lost r1 r2 r3 ⊢
  refine Classical.or_iff_not_imp_left.2 fun n => ?_
  have nb := fun x => n (q3 (decide_eq_true x))
  obtain ⟨v', a', no, s1, s2, s3⟩ := rest_parts (O := O) (code := code) (W := W) (w := w) (plaintOf c a.nat y.x.1) (Y.swap s ())
  obtain ⟨l', g2⟩ := g2 q1 (hw ▸ Bool.eq_false_iff.2 fun x => nb (.inl x))
  have q := at_of (Y.always_at g2 (h2 _ _)) s3
  suffices LostJ W (plaintOf c a.nat y.x.1) w (Y.swap s ()) v' a'.1 no by rw [decide_eq_true this] at q; exact q rfl
  rcases lost with x | ⟨ne, ⟨x, x'⟩ | ⟨b1, b2, b3, b4, b5, b6, b7, b8, x⟩⟩
  · exact .inl x
  · refine .inr (.inl ⟨?_, x'⟩)
    show (if ¬ s.told.headD 0 ≠ 0 then 2 else if _ then 3 else 4) ≤ s.lates
    split <;> split at x <;> first | omega | contradiction | (split <;> omega)
  replace ne : y.x.1 ≠ [] := ne
  replace b6 : a.nat.length = 67 := b6
  have en : (named c).2.nat = c.2.nat.take 64 := List.map_take ..
  obtain ⟨p1, p2, p3, p4⟩ := plaint_parts (charge_nat (c := c) (a := a) q1) (by rw [List.length_take, C.rd_len, b4]; rfl)
    (by rw [Terms.cut, List.length_take, List.length_drop, b6]; rfl) (q2 ne).2
  have nl := fun x => nb (.inr (.inr ⟨b1, b2, fun h m P u => (b3 h m P u).trans en.symm, x⟩))
  unfold F.Lost at nl
  rw [y2] at nl
  rw [p4] at s1
  rw [Plaint.first, if_neg p1, p2, charge_nat q1] at s2
  rw [List.append_assoc] at r3
  cases s2.unique r3
  refine .inr (.inr ⟨b1, b4, b5, x.imp_right fun ⟨m, x⟩ => ⟨m, x.imp (fun ⟨k, k1, k2⟩ => ⟨k, k1, k2, fun u => ?_⟩) fun ⟨ov, x⟩ => ⟨ov, ?_⟩⟩⟩)
  · have hj := hon _ _ (m.2 k k1)
    rw [u, p3] at hj
    obtain ⟨_, u1, u2⟩ := Gives.bind_iff.1 y4
    obtain ⟨_, u3, rfl⟩ := Gives.bind_iff.1 u1
    rw [en] at u2 u3
    cases u3.unique r2
    rw [← show _ = Terms.cut a.nat 3 64 from b8 hj] at s1
    simp only [Nat.add_sub_cancel] at u2
    rw [← u2.unique s1]
    exact Bool.of_not_eq_false fun f => nl (.inl ⟨ne, hj, f⟩)
  rw [p2, p3]
  split at x
  · next md => exact .inr (.inl ⟨md, p1, x⟩)
  next md =>
  refine .inl ⟨x.1, x.2.elim (fun kd em => ?_) id, md⟩
  have hi := hon _ _ (m.2 _ x.1)
  obtain ⟨_, u0, u⟩ := mapM_at y5 (List.getElem?_range (q2 ne).1)
  obtain ⟨_, u1, u⟩ := Gives.bind_iff.1 u
  obtain ⟨_, u2, u⟩ := Gives.bind_iff.1 u
  obtain ⟨_, u3, rfl⟩ := Gives.bind_iff.1 u
  obtain ⟨_, u4, rfl⟩ := Gives.bind_iff.1 u2
  cases u1.unique y3
  rw [en] at u3 u4
  cases u4.unique r1
  rw [← List.append_assoc, charge, ← show _ = Terms.cut a.nat 3 64 from b7 hi] at r3
  simp only [Nat.add_sub_cancel_left] at u3
  cases u3.unique r3
  exact nl (.inr (.inl ⟨kd, hi, by rw [u0, decide_eq_true ne, decide_eq_false (not_not_intro em)]⟩))
theorem settles_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : F.Firsts Rep') (H : F.Found) (hB : Bytewise Rep')
    (hJ : Sits J RepJ) : Settles code R J ask (reduceG tailS finS code room) := by
  refine bounded_by hR (m := 2) (ghost := ghostS Rep') ⟨fun _ _ _ B => unsettled_eq B _ _, fun W c w B q n hW => core_cost hR hS hJ hW,
    fun _ _ _ x _ => ghostS_few x, tailS_short, ⟨by decide, fun U => SR.keys_mild U _ _⟩,
    fun W U cap np nk cm sm A _ _ _ _ => Rat.le_trans (tailS_rare W U cap np nk cm sm A) (cons_ge ..), fun W hW E pad Ω L hE hp c w σ t b gs fs u h => ?_⟩
  obtain ⟨y, b', v, b'', g1, g2, g3, k⟩ := tailS_gives (L := L) (c := c) h
  refine ⟨y, t, b', v, b'', g1, g2, g3, id, fun B => Always.bind ((cut_always B).mono fun s x => (settle_at (Q := fun z => _ ∧ (_ → Clash Ω (asks Ω (F.ghostD Rep' c.1 w z)))) 
    (phase_core h hR hE hp hL hS hF H hB (named c)) (disputeCoord_core h hR hE hp hJ) h.flag (fun p a e => ?_) x).mono fun z ⟨e, q⟩ l => ?_)⟩
  · rw [input_eq h, Option.isSome_map] at e
    exact (fileAt_ok h (Option.get_mem e)).1
  subst e
  have q := q (of_decide_eq_true l)
  rcases k with k | k | k
  · exact .inr (.inr ⟨q.elim (·.1) (·.1), .inl k⟩)
  · exact .inr (.inr ⟨q.elim (·.1) (·.1), .inr k⟩)
  · exact .inl (q.elim (fun q => (q.2 k.1).mono (ghostS_sub z).2) fun q => (q.2 k.2).mono (ghostS_sub z).1)
end Threshold.Moulin.Out.S
