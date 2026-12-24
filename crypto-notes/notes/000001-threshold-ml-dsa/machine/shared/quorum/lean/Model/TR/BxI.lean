import Model.TR.BxH
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {α β : Type} {x : SB K} {z : RW K}
attribute [local irreducible] unifT

theorem hid_easy {h : Nat} {u : KCall K} (hu : hid u = true) : Easy (.eval h u) := by cases u <;> first | trivial | cases hu
theorem post_eval {h : Nat} {u : KCall K} (hu : Easy (.eval h u)) :
    Post c (getBig (.eval h u)) x fun v y => ans y.1 (x.1.name h) u = some v ∧ y.1.names = x.1.names ∧ Grow x y :=
  Post.getBig hu fun v y o => by
    obtain ⟨ev, _, h2, v', e, h6, _⟩ := o
    cases e; exact ⟨h6, h2, ev.1⟩
theorem post_evals {ε : Type} (hd : ε → Nat) (cl : ε → KCall K) (φ : ε → Big → α) (l : List ε) (h : ∀ e ∈ l, hid (cl e) = true) :
    Post c (each (fun e => (getBig (.eval (hd e) (cl e))).map (φ e)) l) x fun as y => (∃ bs : List Big, bs.length = l.length ∧
      as = (l.zip bs).map (fun e => φ e.1 e.2) ∧ ∀ e ∈ l.zip bs, ans y.1 (x.1.name (hd e.1)) (cl e.1) = some e.2) ∧
      y.1.names = x.1.names ∧ Grow x y := by
  induction l generalizing x with
  | nil => exact Post.ret ⟨⟨[], rfl, rfl, fun _ h => by cases h⟩, rfl, .refl x⟩
  | cons a l ih =>
    refine ((post_eval (hid_easy (h a List.mem_cons_self))).map (S := fun b y => ∃ v, b = φ a v ∧
      ans y.1 (x.1.name (hd a)) (cl a) = some v ∧ y.1.names = x.1.names ∧ Grow x y)
      fun v y p => ⟨v, rfl, p⟩).bind fun b y ⟨v, eb, p1, p2, p4⟩ => ?_
    have nm : ∀ n, y.1.name n = x.1.name n := fun n => by simp only [ISt.name, p2]
    refine (ih fun e he => h e (List.mem_cons_of_mem _ he)).map
      fun as y' ⟨⟨bs, q1, q2, q3⟩, q4, q6⟩ => ⟨⟨v :: bs, by simp [q1], by simp [eb, q2], fun e he => ?_⟩, q4.trans p2, p4.trans q6⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact q6.ansv p1
    · exact nm _ ▸ q3 e he
theorem map_id' (T : BP K α) : T.map (fun a => a) = T := by
  induction T with
  | ret a => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem zip_snd {ε : Type} : ∀ (l : List ε) (bs : List Big), bs.length = l.length → (l.zip bs).map (fun e => e.2) = bs :=
  fun _ _ h => List.map_snd_zip (Nat.le_of_eq h)
theorem post_evals' {ε : Type} (hd : ε → Nat) (cl : ε → KCall K) (l : List ε) (h : ∀ e ∈ l, hid (cl e) = true) :
    Post c (each (fun e => getBig (.eval (hd e) (cl e))) l) x fun bs y => bs.length = l.length ∧
      (∀ e ∈ l.zip bs, ans y.1 (x.1.name (hd e.1)) (cl e.1) = some e.2) ∧ y.1.names = x.1.names ∧ Grow x y := by
  have := post_evals (c := c) (x := x) hd cl (fun _ v => v) l h
  simp only [map_id'] at this
  exact this.mono fun as y ⟨⟨bs, q1, q2, q3⟩, q⟩ => by rw [q2, zip_snd l bs q1]; exact ⟨q1, q3, q⟩
theorem hid_fcall (rid : Y) (m : Bool) (l : Lab) (a b : Id) : hid (fcall rid m l a b : KCall K) = true := by unfold fcall; split <;> rfl
theorem fetch_eq (R : Par) (i : Id) (rid : Y) (pk : Id → Nat) (rk : List (Id × Nat)) : fetch (K := K) R i rid pk rk =
    (each (fun e : Nat × Lab × Id × Id => getBig (.eval e.1 (fcall rid false e.2.1 e.2.2.1 e.2.2.2))) (fcalls R i pk rk)).bind fun bp =>
      (each (fun e : Nat × Lab × Id × Id => getBig (.eval e.1 (fcall rid true e.2.1 e.2.2.1 e.2.2.2))) (fcalls R i pk rk)).map fun bq =>
        mkS (fcalls R i pk rk) bp bq := rfl
def NoTag (k : KCall K) : Prop := hid k = true ∧ ∀ nm a b th v, k ≠ .echo nm a b th v
theorem notag_fcall (rid : Y) (m : Bool) (l : Lab) (a b : Id) : NoTag (fcall rid m l a b : KCall K) :=
  ⟨hid_fcall _ _ _ _ _, fun _ _ _ _ _ => by unfold fcall; split <;> exact fun e => (by cases e)⟩
theorem allQ_fetch {p : BQ K → Prop} {R : Par} {i : Id} {rid : Y} {pk : Id → Nat} {rk : List (Id × Nat)}
    (h : ∀ e ∈ fcalls R i pk rk, ∀ m, p (.eval e.1 (fcall rid m e.2.1 e.2.2.1 e.2.2.2))) : AllQ p (fetch R i rid pk rk) := by
  rw [fetch_eq]
  exact (AllQ.each fun e he => .getBig (h e he _)).bind fun _ => (AllQ.each fun e he => .getBig (h e he _)).map _
theorem post_fetch {R : Par} {i : Id} {rid : Y} {pk : Id → Nat} {rk : List (Id × Nat)} : Post c (fetch R i rid pk rk) x fun kn y =>
      Fetched y.1 rid (fcalls R i pk rk) kn ∧ NewP x y fun k => NoTag k.2 := by
  refine Post.and ?_ (Post.newP (allQ_fetch fun e _ m => .inr ⟨hid_easy (hid_fcall ..), _, _, rfl, notag_fcall ..⟩))
  rw [fetch_eq]
  refine (post_evals' _ _ _ fun e he => hid_fcall ..).bind fun bp y ⟨p1, p2, p3, _⟩ => ?_
  have nm : ∀ n, y.1.name n = x.1.name n := fun n => by simp only [ISt.name, p3]
  refine (post_evals' _ _ _ fun e he => hid_fcall ..).map fun bq y' ⟨q1, q2, q3, q5⟩ => ?_
  have nm' : ∀ n, y'.1.name n = y.1.name n := fun n => by simp only [ISt.name, q3]
  exact ⟨bp, bq, rfl, p1, q1, fun e he => by rw [nm', nm]; exact q5.ansv (p2 e he), fun e he => by rw [nm']; exact q2 e he⟩
theorem tri_fetch {D} {R : Par} {i : Id} {rid : Y} {pk : Id → Nat} {rk : List (Id × Nat)} (hs : Same x z) (so : Sound x) :
    Tri c D (fetch R i rid pk rk) (.ret ()) x z fun kn y _ z' => Both x z y z' ∧ z'.x = z.x ∧ z'.known = z.known ∧
      y.1.names = x.1.names ∧ Fetched y.1 rid (fcalls R i pk rk) kn ∧ NewP x y fun k => NoTag k.2 :=
  ((tri_ghost (allQ_fetch fun _ _ _ => ⟨_, _, rfl, hid_fcall ..⟩) hs so).post post_fetch).mono
    (fun _ _ _ _ q => ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2⟩) fun _ _ q => q
theorem each_map {ε ε' : Type} (f : ε' → BP K α) (g : ε → ε') (l : List ε) : each f (l.map g) = each (fun e => f (g e)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, each, ih]
theorem mem_zip_map {ε δ : Type} {φ : ε → Big → δ} : ∀ {l : List ε} {bs : List Big} {e : ε × δ},
    e ∈ l.zip ((l.zip bs).map fun u => φ u.1 u.2) → ∃ v, (e.1, v) ∈ l.zip bs ∧ e.2 = φ e.1 v
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: l, b :: bs, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, List.mem_cons_self, rfl⟩
    · obtain ⟨v, h1, h2⟩ := mem_zip_map h; exact ⟨v, List.mem_cons_of_mem _ h1, h2⟩
theorem allQ_mkTags {p : BQ K → Prop} {pk : Id → Nat} {i : Id} {th : Y} {l : List (Tn × Id × Vec)}
    (h : ∀ e ∈ l, p (.eval (pk e.2.1) (.echo e.1 i e.2.1 th e.2.2))) : AllQ p (mkTags pk i th l) :=
  AllQ.each fun e he => (AllQ.getBig (h e he)).map _
theorem tri_mkTags {D} {P : RProc K} {th : Y} {tl : List (Tn × Id)} {v : Vec} (hs : Same x z) (so : Sound x) :
    Tri c D (mkTags P.pk P.i th (tl.map fun e => (e.1, e.2, tval (P.at c.U).f e.1 v e.2))) (.ret ()) x z fun tg y _ z' =>
      Both x z y z' ∧ z'.x = z.x ∧ z'.known = z.known ∧ y.1.names = x.1.names ∧ TagsOf c.U y.1 P th tl v tg ∧
      NewP x y fun k => ∃ e ∈ tl, k = (y.1.name (P.pk e.2), .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2)) := by
  have p1 : Post c (mkTags P.pk P.i th (tl.map fun e => (e.1, e.2, tval (P.at c.U).f e.1 v e.2))) x fun tg y => TagsOf c.U y.1 P th tl v tg := by
    unfold RO.mkTags; rw [each_map]
    refine (post_evals (fun e : Tn × Id => P.pk e.2) (fun e => .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2)) (fun e b => (e.2, b.take 32)) tl
      fun e he => rfl).mono fun tg y ⟨⟨bs, q1, q2, q3⟩, q4, _⟩ => ⟨by simp [q2, q1], fun e he => ?_⟩
    rw [q2] at he
    obtain ⟨u, h1, h2⟩ := mem_zip_map (φ := fun (e : Tn × Id) (b : Big) => (e.2, b.take 32)) he
    exact ⟨u, by simp only [ISt.name, q4]; exact (ans_no _ _ rfl).symm.trans (q3 _ h1), h2⟩
  have p2 := Post.evals (c := c) (x := x) (A := fun a k => ∃ e ∈ tl, a = P.pk e.2 ∧ k = .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2))
    (allQ_mkTags (pk := P.pk) (i := P.i) (th := th) (l := tl.map fun e => (e.1, e.2, tval (P.at c.U).f e.1 v e.2)) fun e he => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he; exact ⟨trivial, _, _, rfl, a, ha, rfl, rfl⟩)
  refine (((tri_ghost (allQ_mkTags fun _ _ => ⟨_, _, rfl, rfl⟩) hs so).post p1).post p2).mono (fun tg y _ v' q => ?_) fun _ _ q => q
  obtain ⟨⟨⟨B, a1, a2, a3⟩, t⟩, _, N⟩ := q
  refine ⟨B, a1, a2, a3, t, N.mono fun k ⟨a, u, h1, e, he, h2, h3⟩ => ⟨e, he, ?_⟩⟩
  rw [h1, h2, h3, gkey_no _ _ rfl]; simp only [ISt.name, a3]

theorem tri_gams {ks : List (GK K)} {vs : List Big} (hl : vs.length = ks.length)
    (h : ∀ e ∈ ks.zip vs, readable e.1 = true ∧ look z.Γ e.1 = some e.2) :
    Tri c No (.ret ()) (eachM gam ks) x z fun _ y b z' => y = x ∧ b = vs ∧ z' = z := by
  induction ks generalizing vs with
  | nil => cases vs with
    | nil => exact Tri.ret ⟨rfl, rfl, rfl⟩
    | cons => cases hl
  | cons k ks ih => cases vs with
    | nil => cases hl
    | cons v vs =>
      refine Tri.bindR (R := fun b z' => b = v ∧ z' = z) (Tri.gamR (h _ List.mem_cons_self).1 (h _ List.mem_cons_self).2) fun b z' ⟨e1, e2⟩ => ?_
      subst e1 e2
      refine Tri.bindR (R := fun b z'' => b = vs ∧ z'' = z') (ih (by simpa using hl) fun e he => h e (List.mem_cons_of_mem _ he))
        fun b' z'' ⟨e1, e2⟩ => ?_
      subst e1 e2; exact Tri.ret ⟨rfl, rfl, rfl⟩
theorem tags_list {U : Setup} {b : ISt K} {P : RProc K} {th : Y} {v : Vec} : ∀ {tl : List (Tn × Id)} {tg : List (Id × Bytes)},
    TagsOf U b P th tl v tg → ∃ zs : List Big, zs.length = tl.length ∧ tg = (tl.zip zs).map (fun e => (e.1.2, e.2.take 32)) ∧
      ∀ e ∈ tl.zip zs, valAt b (b.name (P.pk e.1.2)) (.echo e.1.1 P.i e.1.2 th (tval (P.at U).f e.1.1 v e.1.2)) = some e.2
  | [], [], _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | [], _ :: _, h => by cases h.1
  | _ :: _, [], h => by cases h.1
  | a :: tl, t :: tg, h => by
    obtain ⟨u, h1, h2⟩ := h.2 (a, t) List.mem_cons_self
    obtain ⟨zs, q1, q2, q3⟩ := tags_list (tl := tl) (tg := tg) ⟨by simpa using h.1, fun e he => h.2 e (List.mem_cons_of_mem _ he)⟩
    refine ⟨u :: zs, by simp [q1], by rw [List.zip_cons_cons, List.map_cons, ← q2]; exact congrArg (· :: tg) h2, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact q3 e he
theorem Same.name (hs : Same x z) (h : Nat) : z.x.1.name h = x.1.name h := by rw [hs.eq]; rfl
theorem tri_sTagsR {P Pe : RProc K} {th : Y} {tl : List (Tn × Id)} {v : Vec} {tg : List (Id × Bytes)} (hs : Same x z)
    (e : Pe.pk = P.pk ∧ Pe.i = P.i ∧ Pe.hd = P.hd) (h : TagsOf c.U x.1 P th tl v tg) :
    Tri c No (.ret ()) (sTags c.U Pe th tl v) x z fun _ y u z' => y = x ∧ z' = z ∧
      u = (tg, tl.map fun e => (x.1.name (P.pk e.2), .echo e.1 P.i e.2 th (tval (P.at c.U).f e.1 v e.2))) := by
  obtain ⟨zs, q1, q2, q3⟩ := tags_list h
  have ef : (Pe.at c.U).f = (P.at c.U).f := by unfold RProc.at; rw [e.2.2]
  unfold sTags
  refine Tri.get ?_
  simp only [hs.name, e.1, e.2.1, ef]
  refine Tri.bindR (R := fun b z' => b = zs ∧ z' = z) (tri_gams (by simp [q1]) fun e he => ?_) fun b z' ⟨e1, e2⟩ => ?_
  · rw [List.zip_map_left] at he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    exact ⟨by simp [readable], (hs.gam _ _ rfl (.inr (.inr (Option.isSome_iff_exists.2 ⟨_, q3 u hu⟩)))).trans (q3 u hu)⟩
  · subst e1 e2; exact Tri.ret ⟨rfl, rfl, by rw [q2]⟩
theorem tri_looks {ε : Type} (f : ε → GK K) (l : List ε)
    (h : ∀ a ∈ l, (look z.Γ (f a)).isSome ∧ (readable (f a) = true ∨ (f a ∈ z.used → f a ∈ z.known))) :
    Tri c No (.ret ()) (eachM (fun a => look' (f a)) l) x z fun _ y bs z' => y = x ∧ bs.length = l.length ∧
      (∀ e ∈ l.zip bs, look z.Γ (f e.1) = some e.2) ∧
      ∃ kl, z' = { z with known := kl ++ z.known } ∧ ∀ k ∈ kl, readable k = false ∧ ∃ a ∈ l, k = f a := by
  induction l generalizing z with
  | nil => exact Tri.ret ⟨rfl, rfl, fun _ h => (by cases h), [], rfl, fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self).1
    refine Tri.bindR (R := fun b z' => b = v ∧ ∃ kl, z' = { z with known := kl ++ z.known } ∧ ∀ k ∈ kl, readable k = false ∧ k = f a)
      ((Tri.lookR (h a List.mem_cons_self).2 hv).mono (fun _ _ _ _ q => ⟨q.1, q.2.1, ?_⟩) fun _ _ q => q) fun b z₁ ⟨e1, kl, e2, e3⟩ => ?_
    · rw [q.2.2]; split
      · exact ⟨[], rfl, fun _ h => by cases h⟩
      · rename_i r; exact ⟨[f a], rfl, fun k h => by rw [List.mem_singleton.1 h]; exact ⟨by simpa using r, rfl⟩⟩
    · subst e1 e2
      refine Tri.bindR (ih fun a' ha => ⟨(h a' (List.mem_cons_of_mem _ ha)).1, (h a' (List.mem_cons_of_mem _ ha)).2.imp_right
        fun q u => List.mem_append_right _ (q u)⟩) fun bs z₂ ⟨g1, g2, kl', g3, g4⟩ => ?_
      refine Tri.ret ⟨rfl, by simp [g1], fun e he => ?_, kl' ++ kl, by rw [g3, List.append_assoc], fun k hk => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact hv
        · exact g2 e he
      · rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨r, a', ha, e⟩ := g4 k hk; exact ⟨r, a', List.mem_cons_of_mem _ ha, e⟩
        · exact ⟨(e3 k hk).1, a, List.mem_cons_self, (e3 k hk).2⟩
theorem Same.gkey (hs : Same x z) (n : KN K) (u : KCall K) : gkey z.x.1 n u = gkey x.1 n u := gkey_eq (by rw [hs.eq]; rfl) n u
theorem gkey_eta (b : ISt K) (n : KN K) (u : KCall K) : gkey b n u = ((gkey b n u).1, u) := Prod.ext rfl (gkey_snd b n u)
theorem NoTag.echo {u : KCall K} (h : NoTag u) : u.isEcho = false := by cases u <;> first | rfl | exact absurd rfl (h.2 _ _ _ _ _)
theorem Same.ans (hs : Same x z) (n : KN K) {u : KCall K} (hu : NoTag u) : look z.Γ (TR.gkey x.1 n u) = TR.ans x.1 n u := by
  rw [gkey_eta]; exact hs.gam _ _ hu.1 (.inl hu.echo)
theorem tri_readS {rid : Y} {l : List (Nat × Lab × Id × Id)} (hs : Same x z)
    (h : ∀ e ∈ l, ∀ m, let k := gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2)
      (valAt x.1 k.1 k.2).isSome ∧ (readable k = true ∨ (k ∈ z.used → k ∈ z.known))) :
    Tri c No (.ret ()) (readS z.x.1 rid l) x z fun _ y kn z' => y = x ∧ Fetched x.1 rid l kn ∧
      ∃ kl, z' = { z with known := kl ++ z.known } ∧ ∀ k ∈ kl, readable k = false ∧
        ∃ e ∈ l, ∃ m, k = gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2) := by
  unfold readS; simp only [hs.name, hs.gkey]
  have st : ∀ m, ∀ e ∈ l, (look z.Γ (gkey x.1 (x.1.name e.1) (fcall rid m e.2.1 e.2.2.1 e.2.2.2))).isSome := fun m e he => by
    have := (h e he m).1; rw [gkey_snd] at this; rw [hs.ans _ (notag_fcall ..)]; exact this
  refine Tri.bindR (tri_looks _ l fun e he => ⟨st false e he, (h e he false).2⟩) fun bp z₁ ⟨p1, p2, kl, p3, p4⟩ => ?_
  subst p3
  refine Tri.bindR (tri_looks _ l fun e he => ⟨st true e he, (h e he true).2.imp_right fun q u => List.mem_append_right _ (q u)⟩)
    fun bq z₂ ⟨q1, q2, kl', q3, q4⟩ => Tri.ret ⟨rfl, ⟨bp, bq, rfl, p1, q1, fun e he => (hs.ans _ (notag_fcall ..)).symm.trans (p2 e he),
      fun e he => (hs.ans _ (notag_fcall ..)).symm.trans (q2 e he)⟩, kl' ++ kl, by rw [q3, List.append_assoc], fun k hk => ?_⟩
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨r, e, he, a⟩ := q4 k hk; exact ⟨r, e, he, true, a⟩
  · obtain ⟨r, e, he, a⟩ := p4 k hk; exact ⟨r, e, he, false, a⟩

end E2E.TR
