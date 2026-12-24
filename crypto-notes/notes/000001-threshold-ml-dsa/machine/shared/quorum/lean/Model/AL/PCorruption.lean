import Model.AL.PMono
import Model.AL.Flat
/-! The invariant lasts when parties are corrupted, and the corruption is legal. -/
namespace E2E.AL.P
open Lean.Grind MM Fields Classical Skel E2E.PA
open MM.Share (FirstRound LongOpens)
attribute [local irreducible] readLong valV

section
variable {F : Type} [Field F] {pt : Id → F} {f len : Nat} {S H H' : List Id} (sub : ∀ j ∈ H', j ∈ H)
include sub
theorem first_less {sh g j Q} (x : FirstRound pt f len S H sh g j Q) : FirstRound pt f len S H' sh g j Q :=
  let ⟨l, a, b⟩ := x; ⟨l, fun i m => a i (sub i m), b⟩
theorem long_less {sh o} (x : LongOpens pt f len S H (fun _ => H) sh o) : LongOpens pt f len S H' (fun _ => H') sh o :=
  let ⟨Q, c, a, b⟩ := x
  ⟨Q, c, fun g m => let ⟨u, l, v, w⟩ := a g m; ⟨fun j k => first_less sub (u j (sub j k)), l, fun j k => v j (sub j k), w⟩, b⟩
end

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {D : Nat → Prop} {i : Fin 128} {pl : List (Nat × Id)}
theorem mem_places {n j} : (n, j) ∈ placesOf U D i s ↔ ∃ r, s.runs[n]? = some r ∧
    ((Hits U D i (r.hd.desc, i) ∧ j = oldId i) ∨ (Hits U D i (r.hd.newDesc, i) ∧ j = newId i)) := by
  unfold placesOf
  simp only [List.mem_flatMap, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  refine ⟨fun ⟨r, m, a, b⟩ => ?_, fun ⟨r, a, b⟩ => ⟨r, n, a, b.imp (fun x => ⟨x.1, rfl, x.2⟩) fun x => ⟨x.1, rfl, x.2⟩⟩⟩
  rcases b with ⟨b, rfl, c⟩ | ⟨b, rfl, c⟩
  · exact ⟨r, a, .inl ⟨b, c⟩⟩
  · exact ⟨r, a, .inr ⟨b, c⟩⟩
theorem old_ne_new (a b : Fin 128) : oldId a ≠ newId b := fun e => by
  have := congrArg Fin.val e; have := a.isLt; simp only [oldId, newId] at *; omega
theorem newId_inj {a b : Fin 128} (e : newId a = newId b) : a = b :=
  Fin.ext (by have := congrArg Fin.val e; simp only [newId] at this; omega)
theorem bad_addOn (d : Nat) (a : Fin 128) : ((U.addOn D i).com d).bad a = ((U.com d).bad a || decide (Hits U D i (d, i) ∧ a = i)) := by
  rw [Bool.eq_iff_iff]
  simp only [Cmt.bad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, cor_addOn (p := (d, a))]
  show (a.val < (U.com d).N ∧ _) ↔ _
  exact ⟨fun ⟨x, y⟩ => y.imp (⟨x, ·⟩) fun z => ⟨⟨rfl, z.2⟩, z.1⟩, fun y => y.elim (fun z => ⟨z.1, .inl z.2⟩)
    fun z => ⟨z.2 ▸ z.1.2.2.1, .inr ⟨z.2, z.1.2⟩⟩⟩
theorem par_addOn {n r} (e : s.runs[n]? = some r) : more (placesOf U D i s) n (U.par r.hd) = (U.addOn D i).par r.hd := by
  show _ = { U.par r.hd with C := ((U.addOn D i).par r.hd).C }
  unfold more; congr 1; funext j
  have k : ∀ {p : Rid → Prop}, (∃ r', s.runs[n]? = some r' ∧ p r') ↔ p r :=
    ⟨fun ⟨_, a, b⟩ => by rw [e] at a; cases a; exact b, fun b => ⟨r, e, b⟩⟩
  by_cases c : j.val < 128
  · obtain ⟨a, rfl⟩ := exists_old c
    rw [par_C_old, par_C_old, bad_addOn]; congr 1
    exact decide_eq_decide.2 (mem_places.trans (k.trans ⟨fun x => x.elim (fun y => ⟨y.1, oldId_inj y.2⟩)
      fun y => absurd y.2 (old_ne_new _ _), fun y => .inl ⟨y.1, congrArg _ y.2⟩⟩))
  · obtain ⟨a, rfl⟩ := exists_new (Nat.le_of_not_lt c)
    rw [par_C_new, par_C_new, bad_addOn]; congr 1
    exact decide_eq_decide.2 (mem_places.trans (k.trans ⟨fun x => x.elim (fun y => absurd y.2.symm (old_ne_new _ _))
      fun y => ⟨y.1, newId_inj y.2⟩, fun y => .inr ⟨y.1, congrArg _ y.2⟩⟩))
theorem hon_sub (hd : Head) (l : List Id) : ∀ j ∈ ((U.addOn D i).par hd).hon l, j ∈ (U.par hd).hon l := fun _ m =>
  hon_more (by rw [par_addOn (D := D) (i := i) (s := { runs := [⟨hd, .nil, fun _ => 0⟩] }) (n := 0) rfl]; exact m)
theorem all_less {hd n w e} (x : h.All (U.par hd) n w e) : (remark pl h).All ((U.addOn D i).par hd) n w e :=
  fun j m => remark_formed.2 (x j (hon_sub hd _ j m))

theorem wEnt {n r a j th x nm} (y : EntFact U E s h n r a j th x nm) : EntFact (U.addOn D i) E s (remark pl h) n r a j th x nm := by
  have l := hon_sub (U := U) (D := D) (i := i) r.hd (U.par r.hd).S
  cases nm with
  | omega => exact ⟨remark_formed.2 y.1, y.2⟩
  | Tz => exact ⟨let ⟨v, a, b⟩ := y.1; ⟨v, remark_formed.2 a, b⟩, y.2⟩
  | T => exact let ⟨v, Q, u, a, b, c, d, f⟩ := y; ⟨v, Q, u, all_less a, fun g m => first_less l (b g m), c, remark_formed.2 d, f⟩
  | load => exact let ⟨v, a, b⟩ := y; ⟨v, remark_formed.2 a, b⟩
  | loaded => exact let ⟨v, a, b, c⟩ := y; ⟨v, all_less a, fun g m => first_less l (b g m), fun g m => first_less l (c g m)⟩
  | _ => trivial
theorem wPost {n r P cs} (y : PostFact U E s h n r P cs) : PostFact (U.addOn D i) E s (remark pl h) n r P cs :=
  have l := hon_sub (U := U) (D := D) (i := i) r.hd (U.par r.hd).S
  ⟨let ⟨c, a, b⟩ := y.pass; ⟨c, remark_passed.2 a, b⟩, fun a b => remark_formed.2 (y.k23 a b), fun a b => remark_formed.2 (y.k24 a b), y.tie,
   fun a b => wEnt (y.k25 a b), fun a b => remark_formed.2 (y.b16 a b), fun a b => wEnt (y.b17 a b),
   fun a b => let ⟨v, c, d, e⟩ := y.b18 a b; ⟨v, all_less c, ⟨d.1, long_less l d.2⟩, e.1, long_less l e.2⟩⟩
theorem wAgree {n c} (y : Agree U s n c) : Agree (U.addOn D i) s n c :=
  let ⟨r, a, b⟩ := y; ⟨r, a, fun k m => b k (hon_sub _ _ k m)⟩
theorem wDisk {m j p k d} (y : DiskFact U E s h m j p k d) : DiskFact (U.addOn D i) E s (remark pl h) m j p k d := by
  obtain ⟨dk, r, cs, a, b, c, d, f, ⟨c0, p0⟩, o, n, r', x1, x2, x3, x4, u, c1, x5⟩ := y
  refine ⟨dk, r, cs, a, b, c, d, f, ⟨c0, remark_passed.2 p0⟩, ?_, n, r', x1, x2, remark_root.2 x3, x4, u, c1, remark_passed.2 x5⟩
  exact o.imp_left fun ⟨y1, y2, y3, v, tt, y4, y5, y6⟩ => ⟨y1, y2, y3, v, tt, all_less y4, ⟨y5.1, long_less (hon_sub _ _) y5.2⟩, y6⟩
theorem wCall {x} (y : CallFact U E s h x) : CallFact (U.addOn D i) E s (remark pl h) x := by
  obtain ⟨q, z⟩ := x
  cases q with
  | form n a u => cases z with
    | vec v =>
      refine ⟨y.1, ?_⟩
      cases u with
      | tz => exact ⟨y.2.1, wAgree y.2.2⟩
      | tee => exact wAgree y.2
      | _ => exact y.2
    | _ => trivial
  | store m j p k d => exact wDisk y
  | _ => exact y

theorem Inv.kill (I : Inv U E s h cap) : Inv U E (killed U D i s) h cap := by
  have get : ∀ {t : Nat} {Q}, (killed U D i s).procs[t]? = some Q → ∃ P, s.procs[t]? = some P ∧ (Q = P ∨ Q = { P with dead := true }) :=
    fun x => by
      rw [killed, List.getElem?_map] at x
      obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 x
      exact ⟨P, a, by split; exact .inr rfl; exact .inl rfl⟩
  have gr : Grow s h (killed U D i s) h :=
    ⟨Ext.refl h, List.prefix_refl _, fun _ x => x, fun _ _ x => x, fun t P x =>
      ⟨_, by rw [killed, List.getElem?_map, x]; rfl, by dsimp only; split; exact PLe.dead P true; exact PLe.refl P⟩,
      fun _ _ _ _ x y => .inl (by obtain ⟨P, a, rfl | rfl⟩ := get x <;> exact ⟨_, a, y, rfl⟩), fun _ x => x⟩
  refine ⟨I.1.step gr I.1.pars I.1.nodup (fun _ x => .inl x) (fun t Q x => ?_) (fun _ x => .inl x) (fun _ x => .inl x)
    (fun _ _ _ _ _ x => .inl x) (fun _ x => .inl x) fun _ _ x => .inl x, I.2.same rfl rfl rfl⟩
  obtain ⟨P, a, rfl | rfl⟩ := get x
  · exact .inl a
  · exact .inr (gProc gr (I.1.procs t P a)).dead
theorem Inv.corruption (I : Inv U E s h cap) : Inv (U.addOn D i) E (killed U D i s) (remark (placesOf U D i s) h) cap := by
  obtain ⟨J, C⟩ := I.kill (D := D) (i := i)
  refine ⟨⟨List.ext_getElem? fun n => ?_, J.nodup, J.heads, fun t P a => ?_, fun t a => let ⟨r, b, c⟩ := J.tags t a; ⟨r, b, wEnt c⟩,
    fun x a => (of_remark a).elim (fun ⟨_, e⟩ => by obtain ⟨q, z⟩ := x; cases e; trivial) fun b => wCall (J.calls x b),
    fun n a u v v' sp b c => J.once n a u v v' sp (remark_formed.1 b) (remark_formed.1 c), fun x a => ?_,
    fun p dk a => let ⟨m, j, d, b⟩ := J.disk p dk a; ⟨m, j, d, remark_stored.2 b⟩, fun n a w v b => remark_formed.2 (J.said n a w v b)⟩,
    (remark_firsts _).trans C.kg, fun n => by rw [remark_firsts]; exact C.bat n, remark_blocks.trans C.blk, C.kg_le, C.blk_le⟩
  · rw [remark_par, I.1.pars, List.getElem?_map, List.getElem?_map]
    show _ = Option.map _ s.runs[n]?
    cases e : s.runs[n]? with
    | none => rfl
    | some r => exact congrArg some (par_addOn e)
  · have y := J.procs t P a
    refine ⟨⟨y.st.head, y.st.lt, fun d => Bool.eq_false_iff.2 fun c => ?_, y.st.key, y.st.role⟩, y.idle, fun n ns b =>
      let ⟨c, d, e, f⟩ := y.run n ns b; ⟨c, d, remark_joined.2 e, fun cs k => wPost (f cs k)⟩⟩
    rcases cor_addOn.1 c with c | c
    · rw [y.st.hon d] at c; cases c
    · obtain ⟨Q, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? a)
      by_cases z : Hits U D i Q.p
      · rw [if_pos z] at d; cases d
      · rw [if_neg z] at c; exact z c
  · have y := J.log x a
    cases x with
    | wrote n p k => exact let ⟨u, d, b⟩ := y; ⟨u, d, remark_stored.2 b⟩
    | approved => trivial

theorem places_nodup : (placesOf U D i s).Nodup := by
  unfold placesOf
  refine List.pairwise_flatMap.2 ⟨fun r _ => ?_, ?_⟩
  · split <;> split <;> simp [old_ne_new]
  · have : (s.runs.zipIdx.map (·.2)).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
    refine (List.pairwise_map.1 this).imp fun {a b} ne x hx y hy e => ne ?_
    have k : ∀ (r : Rid × Nat) (p q : Prop) [Decidable p] [Decidable q] x,
        x ∈ (if p then [(r.2, oldId i)] else []) ++ (if q then [(r.2, newId i)] else []) → x.1 = r.2 := fun r p q _ _ x m => by
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at m
      rcases m with m | m <;> rw [m.2]
    rw [← k a _ _ x hx, ← k b _ _ y hy, e]
theorem legal_corruption (I : Inv U E s h cap) :
    LegalCorruption cap h (s.runs.map fun r => sizeOf' U r.hd) (placesOf U D i s) (writers U D i s) := by
  refine ⟨I.general, places_nodup, fun ⟨n, j⟩ m => ?_, fun n m k d R R' par a b => ?_, fun p m => ?_⟩
  · obtain ⟨r, e, c⟩ := mem_places.1 m
    refine ⟨_, sizeOf' U r.hd, I.1.par e, by rw [List.getElem?_map, e]; rfl, ?_, fun l => ?_, ?_⟩
    · rcases c with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [par_C_old, Cmt.bad, c.2.2.2.1, Bool.and_false]
      · rw [par_C_new, Cmt.bad, c.2.2.2.1, Bool.and_false]
    · rcases c with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact c.2.2.1
      · simp only [newId] at l; omega
    · rw [par_addOn e]; exact par_ok (U := U.addOn D i) (I.1.heads r (List.mem_of_getElem? e))
  · obtain ⟨r, e, rfl⟩ := I.1.run_of_par a
    obtain ⟨r', e', rfl⟩ := I.1.run_of_par b
    obtain ⟨_, _, j, p, dk, ⟨_, r2, _, _, _, e2, _, _, _, c, _⟩, _, _, z⟩ := I.1.parent e par
    rw [e'] at e2; cases e2
    rw [par_addOn e, par_addOn e']
    exact follows (U := U.addOn D i) (I.1.heads r (List.mem_of_getElem? e)) (I.1.heads r' (List.mem_of_getElem? e'))
      (c.imp (fun y => ⟨y.1, z.symm.trans y.2.1⟩) fun y => ⟨y.1, z.symm.trans y.2.1⟩)
  · obtain ⟨x, a, b⟩ := List.mem_filterMap.1 m
    cases x with
    | approved => cases b
    | wrote n p' k =>
      dsimp only at b
      split at b
      case isFalse => cases b
      rename_i c; cases b
      obtain ⟨j, d, st⟩ : ∃ j d, h.Stored n j p k d := I.1.log _ a
      obtain ⟨_, y⟩ := id st
      obtain ⟨_, r, _, _, _, e, _, _, _, o, _⟩ : DiskFact U E s h n j p k d := I.1.calls _ y
      have z : Hits U D i (p.1, i) := ⟨rfl, c.2⟩
      refine ⟨n, j, k, d, st, mem_places.2 ⟨r, e, ?_⟩⟩
      rcases o with ⟨_, y1, y2, _⟩ | ⟨_, y1, y2, _⟩
      · exact .inl ⟨y1 ▸ z, by rw [y2, c.1]⟩
      · exact .inr ⟨y1 ▸ z, by rw [y2, c.1]⟩

end E2E.AL.P
