import Adaptive.Records.Statement.Weak
import Adaptive.Records.Proof.LinkTop
/-! # Lasting links by weak tests -/
namespace Adaptive.Records
open Classical Common Tables Tables.Box Net Link
theorem lastsWeak : LastsWeak := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f s J B B' hs P E' w1 w2 w3 w4 w5 pairs μ κ ρ small p
  obtain ⟨s1, ⟨s2, s3⟩, s4⟩ := steps G I α K S T RG N L E r A a q d h n f
  have g := (Tables.weakNamed.2.2.2.1 K _ Prop _ L.box E' P _ q d (2 * h) s2 s3 1 s J B B' id hs (fun pub _ x j =>
    (Set.ncard_le_one (Set.toFinite _)).2 fun e a e' b => L.apart _ _ (a.2.symm.trans b.2)) w1 w2 w3
    (by push_cast; exact w4) (by push_cast; exact w5) (by push_cast; exact small)).1
  push_cast at g
  rw [s4] at g
  have t := realizes G I α S T RG N r (L.relay.run A.shadow) E n f.grows (law_relay rfl (calls_held _ rfl (fun _ => rfl)
    (fun _ => id) (fun _ _ => False.elim ∘ by simp) fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩) f.opens)
  refine s1.trans ?_
  rw [add_comm]
  refine add_le_add_right ?_ _
  rw [← Real.sq_sqrt (show 0 ≤ chance State.point _ P id from ENNReal.toReal_nonneg)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (g.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left t _)) _)) 2
theorem unopened : Unopened := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f
  have sk (pub) : Law.Calls (· matches .open ..) ((player r A).tree pub).skel 0 := by
    obtain ⟨c1, c2, c3⟩ := calls_code (L := L) (pub := pub) (o := (· matches .open ..)) (w := 0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => le_rfl
    refine (congrArg (Law.Calls _ · 0) ((Quantum.skel_after ..).trans (congrArg _ (funext fun _ => (Quantum.skel_after ..).trans
      (congrArg _ (funext fun _ => Quantum.skel_served ..)))))).mpr ?_
    have c4 {β} (p : Prog L.Call Call.Reply β) (s) : (p.serve (code pub) s).Calls (· matches .open ..) 0 :=
      Prog.Calls.serve (k := 0) (m := 0) (fun x s => (c3 x s).mono (by simp)) (Prog.Calls.none p 0) s
    exact (Prog.Calls.bind (c1 _) fun _ => .bind (c2 _) fun _ => .bind (c4 _ _) fun _ => .map (c1 _)).law
  have hh (pt : _ → _ → _ → (Fin L.box.ν → L.box.E ⊕ K) × L.box.X) (e : L.E) (c : L.box.Call L.Side) (s) : (Box.host pt
      (fun b c s => if b = L.box.dest e then .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s))
      (fun y => call (R := Two (Two (Side.Reply L) fun _ => Option K) fun _ => L.Y) (Sum.inl (Sum.inl y))) c s).Calls
      (· matches .inl (.inr _)) (c matches .open ..).toNat := by
    rcases c with _ | _ | _ | _ | _ <;> simp only [Box.host]
    · split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · generalize pickOne _ = o
      rcases o with _ | _
      · refine .map ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · trivial
    · trivial
    · trivial
    · exact .map (.call_zero rfl _)
  have tb := tabled_beside (Γ := L.Γ) (n := L.n) (logs := True) f.tabled
  refine ⟨fun pub => ⟨sk pub, Quantum.calls_shadow_skel ((player_meets f).2 pub)
      (fun _ u => plain_none (by rintro (_ | _ | _ | _ | _) <;> simp [Box.queried]) u) (sk pub) _⟩, fun pt e b w i h0 h1 => ⟨?_, fun m => ?_⟩,
    host_pointwise (a' := Sum.elim a fun _ => false) State.point _ _ fun y hy => ⟨hy, one_pos, fun _ => trivial⟩⟩
  · refine Quantum.calls_shadow_skel ((wcounts K _ Prop _ L.box _ (player r A) _ q d (2 * h) (player_meets f) tb pt e b w h0 h1).1.2 i)
      (fun _ u => plain_none (by rintro ((_ | _) | _) <;> simp) u) (fun z _ => ?_) _
    dsimp only; split_ifs
    · trivial
    swap; · trivial
    exact Quantum.Weak.calls_wreport _ (fun a _ => .ret a) _ _ _ _ _ _ (Law.calls_map.2 (law_serve (hh pt e) (sk _) _))
  · refine Quantum.calls_shadow_skel ((ncounts K _ Prop _ L.box _ (player r A) _ q d (2 * h) (player_meets f) tb pt e b m w h0 h1).1.2 i)
      (fun _ u => plain_none (by rintro ((_ | _) | _) <;> simp) u) (fun z _ => ?_) _
    dsimp only; split_ifs
    · trivial
    exact fun _ _ => calls_pick _ (fun a _ => .ret a) _ _ _ (Law.calls_map.2 (law_serve (hh pt e) (sk _) _))
theorem signs : Signs := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f m hm j vk
  let c : L.Side → Bool := (· matches .inr (.sign ..))
  let o : L.box.Call L.Side → Bool := fun | .other y => c y | _ => false
  have m0 {β} (p : Prog G RG β) : (machine (L := L) p).Calls o 0 := by
    refine Prog.Calls.via (k := 0) (m := 0) (fun y => ?_) (Prog.Calls.none p 0)
    exact .call_zero rfl _
  have k0 {β} {p : Setting L β} {k} (hp : p.Calls (· matches .sig (.sign ..)) k) : (keys p).Calls o k := by
    refine (Prog.Calls.via (k := 1) (fun y => ?_) hp).mono (one_mul _).le
    rcases y with (_ | _ | _ | _) | _ | _ <;> exact .call _
  have acc (fell pub e u) : (accept (L := L) fell pub e u).Calls (· matches .sig (.sign ..)) 0 := by
    have v (j t s) : (vouched (L := L) fell j t s).Calls (· matches .sig (.sign ..)) 0 := .ite (.pure _ _) (.call_zero rfl _)
    rcases u with ⟨⟨_, _⟩ | _, _⟩
    exacts [.bind (v ..) fun _ => .pure _ 0, .bind (v ..) fun _ => .ite (.pure _ 0) (.ite (.pure _ 0) (.map (.call_zero rfl _)))]
  have rd (p ct z) : (Link.read (L := L) p ct z).Calls o 0 := .map (.call_zero rfl _)
  have cd (pub x s) : (code (L := L) pub x s).Calls o (x matches .admin (.card _) | .admin (.wrap ..) | .admin (.sign ..)).toNat := by
    rcases x with x | ⟨_, ct, z⟩ | x | ⟨x, u, i, k⟩ | ⟨x, u, p, k, t, y⟩
    · exact .map (m0 _)
    · exact .map (rd ..)
    · refine .map (k0 ?_)
      rcases x with _ | _ | _ | _ | _ | _
      · exact .call_one _
      · refine .bind (b := 1) (acc ..) fun w => ?_
        rcases w with _ | w
        exacts [.pure _ _, .map (.call_one _)]
      · exact .call_one _
      all_goals exact .ite (.map (.call_zero rfl _)) (.pure _ _)
    · refine .ite (.bind (a := 0) (b := 0) (k0 (acc ..)) fun w => ?_) (.pure _ _)
      split
      exacts [.map (.bind (rd ..) fun _ => .bind (rd ..) fun _ => .pure _ 0), .pure _ _]
    · refine .ite (.bind (a := 0) (b := 0) (k0 (acc ..)) fun w => ?_) (.pure _ _)
      rcases w with _ | w
      · exact .pure _ _
      · refine .bind (a := 0) (b := 0) (.bind (rd ..) fun _ => .bind (rd ..) fun _ => .pure _ 0) fun b => ?_
        rcases b with _ | b
        exacts [.pure _ _, .map (m0 _)]
  have hP (pub) : Law.Calls o ((player r A).shadow pub) m := by
    refine (congrArg (Law.Calls _ · m) ((Quantum.shadow_after ..).trans (congrArg _ (funext fun _ => Quantum.shadow_after ..)))).mpr ?_
    refine Law.calls_bind.2 (Law.spends_of_calls (m0 _).law (Nat.zero_le _) fun y k l => Law.calls_bind.2
      (Law.spends_of_calls (k0 (k := 0) (.call_zero rfl _)).law (Nat.zero_le _) fun vk k' l' => ?_))
    refine ((Quantum.shadow_serve _ (f.counts.2 _) (fun _ u => Quantum.stays_plain (code_pointwise f.oracle) u) _ _).calls_iff _).1 ?_
    exact Law.calls_bind.2 ((Law.calls_iff.1 (Law.calls_mono (law_serve (cd pub) (hm _) _) (by omega))).imp fun _ _ _ =>
      Law.calls_mono (Prog.Calls.map (m0 _)).law (Nat.zero_le _))
  have hB : Law.Calls c ((game State.point Prop).run (player r A).shadow ()) m := by
    refine law_aside _ fun z _ => Law.calls_map.2 (law_serve (c := o) (fun x s => ?_) (hP _) _)
    rcases x with _ | _ | _ | _ | y <;> simp only [game, Box.host]
    · split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · generalize pickOne _ = w
      rcases w with _ | _ <;> trivial
    · trivial
    · trivial
    · exact .map (.call (Sum.inl y))
  refine fun b _ => Law.calls_map.2 (law_serve (fun x s => ?_) hB _)
  rcases x with y | _ | _ | _ | _
  · exact .map (.call_zero rfl _)
  · exact .pure _ _
  · exact .map (.map (.ite (.sample _ _) (.ite (.pure _ _) (.call_one _))))
  · exact .pure _ _
  · exact .pure _ _
end Adaptive.Records
