import Model.AR.FaceX
import Model.AR.Frame
import Model.AR.EmU
import Model.AR.FnA
/-! One tag under a key that has turned hot. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {e : AK.Await} {n : KN K}

theorem lp_post (h : Nat) (u : KCall K) : Post c (getBig (.eval h u)) x fun _ y => y.2.L = x.2.L := fun r hr => by
  obtain ⟨a, ha, hr⟩ := supp_bind hr
  have e1 : a.2.2.L = x.2.L := by
    obtain ⟨b, hb, ha⟩ := supp_bind ha
    obtain ⟨d, hd, rfl⟩ := supp_map hb
    have e2 : d.1.2 = x.2.L := by
      obtain ⟨t, -, hd⟩ := supp_bind (show (Dist.bind _ _).Supp d from hd)
      obtain ⟨t1, t2⟩ := t
      cases t1 with
      | a _ => rw [supp_pure hd]
      | _ => obtain ⟨b, -⟩ := supp_bind hd; exact b.elim
    dsimp only at ha; split at ha
    · rw [supp_pure ha]; exact e2
    · obtain ⟨_, q, _⟩ := ha; cases q
  obtain ⟨a1, a2⟩ := a
  cases a1 with
  | big _ => rw [supp_pure hr]; exact e1
  | _ => obtain ⟨b, -⟩ := supp_bind hr; exact b.elim
theorem lp_zip_right {α β : Type} : ∀ {l : List α} {r : List β}, r.length = l.length → ∀ b ∈ r, ∃ a, (a, b) ∈ l.zip r
  | a :: _, _ :: _, _, _, .head _ => ⟨a, List.mem_cons_self⟩
  | _ :: _, _ :: _, h, b, .tail _ hb => let ⟨a, ha⟩ := lp_zip_right (Nat.succ.inj h) b hb; ⟨a, List.mem_cons_of_mem _ ha⟩
  | [], _ :: _, h, _, _ => nomatch h
theorem lp_pair_sec (h : isPair n = true) : isVal n = false := by cases n <;> first | rfl | cases h
def OwnE (L : AK.LSt K) (e : AK.Await) : Prop := ∀ y ∈ e.l, L.shut y.2 = false
theorem For.lp_part (f : For x e n) : ∃ ids l, n = .vk e.th e.i e.w ids l ∧
    ∀ a ∈ e.l, isPair (x.1.name a.2) = true → (a.1, x.1.name a.2) ∈ ids.zip l := by
  obtain ⟨-, r, r1, r2, r3⟩ := f
  refine ⟨_, _, r3, fun a ha p => ?_⟩
  obtain ⟨b, hb⟩ := em_zip_left (l := e.l.map fun y => (y.1, x.1.name y.2)) (r := r) (by rw [r1, List.length_map]) _ (List.mem_map_of_mem ha)
  rcases em_comp (r2 _ hb) with ⟨q, _⟩ | ⟨_, q⟩
  · rw [lp_pair_sec p] at q; cases q
  · rw [em_zip_self, ← show b = _ from q]; exact (List.of_mem_zip hb).2
theorem For.lp_gone (so : Sound x) (f : For x e n) : Gone x n ↔ OwnE x.2.L e := by
  refine ⟨fun ⟨_, _, _, _, _, q, g⟩ a ha => ?_, fun o => ?_⟩
  · obtain ⟨ids, l, u, w⟩ := f.lp_part
    rw [u] at q; injection q with _ _ _ _ q
    rcases (f.1 a ha).2 with p | p
    · exact (so.val_not p).2
    · exact Bool.eq_false_iff.2 fun t => (g _ (q ▸ (List.of_mem_zip (w a ha p)).2)).not_cold ((so.hot_iff p).2.1.1 t)
  · obtain ⟨f1, r, r1, r2, r3⟩ := f
    refine ⟨_, _, _, _, _, r3, fun k hk => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hk
    obtain ⟨a, ha⟩ := lp_zip_right (l := e.l.map fun y => (y.1, x.1.name y.2)) (by rw [r1, List.length_map]) b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.of_mem_zip ha).1
    rcases em_comp (r2 _ ha) with ⟨_, _, q⟩ | ⟨q, u⟩
    · rw [show b.2 = _ from q]; trivial
    · have p := (f1 d hd).2.resolve_left (by rw [q]; nofun)
      rw [show b = _ from u]
      exact (so.hot_iff p).2.2.resolve_right fun t => by have := o d hd; rw [(so.hot_iff p).2.1.2 t] at this; cases this
def SentE (x : SB K) (e : AK.Await) : Prop := (look x.1.priv (keyAt x e)).isSome
/-- What a tag leaves alone. -/
structure Fix (x y : SB K) : Prop where
  grow : Grow x y
  names : y.1.names = x.1.names
  L : y.2.L = x.2.L
theorem Fix.refl (x : SB K) : Fix x x := ⟨.refl x, rfl, rfl⟩
theorem Fix.trans {w : SB K} (a : Fix x y) (b : Fix y w) : Fix x w := ⟨a.grow.trans b.grow, b.names.trans a.names, b.L.trans a.L⟩
theorem Fix.name (a : Fix x y) : y.1.name = x.1.name := by funext h; unfold ISt.name; rw [a.names]
theorem Fix.sent (a : Fix x y) (h : SentE x e) : SentE y e := by
  unfold SentE keyAt at *; rw [a.name]; exact twSome (a.grow.priv _) h
theorem Fix.hot (a : Fix x y) : ∀ {n : KN K}, Hot y n → Hot x n
  | .val _, _ => trivial
  | .pair .., h => by unfold Hot HotB at *; rw [← a.L]; exact h
  | .der k _, h => a.hot (n := k) h
  | .hedge _, h => by unfold Hot at *; rw [← a.L]; exact h
  | .base _, h | .vk .., h => h.elim
theorem Fix.gone (a : Fix x y) (h : Gone y n) : Gone x n := let ⟨t, i, w, ids, l, q, g⟩ := h; ⟨t, i, w, ids, l, q, fun k m => a.hot (g k m)⟩
theorem Fix.warm (a : Fix x y) {th w} (h : WarmAt x th w) : WarmAt y th w := fun i ids l m u hu =>
  (h i ids l (a.names ▸ m) u hu).imp (fun q => q.imp_right (twSome (a.grow.priv _))) (·.grow a.grow)
theorem lp_shut (g : Grow x y) (h : look y.1.opened n = none) : look x.1.opened n = none := by
  cases q : look x.1.opened n with
  | none => rfl
  | some t => rw [g.opened _ _ q] at h; cases h
/-- The sums that the tag of e opens. -/
theorem lp_due (so : Sound x) (h : n ∈ dueAt x.1 (keyAt x e)) : ¬ SentE x e ∧ n ∈ x.1.names ∧ look x.1.opened n = none ∧
    ∃ ids l, n = .vk e.th e.i e.w ids l ∧ ∀ u ∈ ids.zip l, x.1.Known e.th e.i e.w u ∨ u.2 = x.1.name e.x.2 := by
  obtain ⟨_, d0, d1, th, i, w, ids, l, q, d2, kn⟩ := mem_dueAt.1 h
  have ex : i = e.i ∧ th = e.th ∧ w = e.w := byContradiction fun ne => due_nil.1 so.due n ⟨d1, th, i, w, ids, l, q, d2,
    fun u hu => (kn u hu).resolve_right fun q => by injection q with _ q; injection q with _ a b d; exact ne ⟨a, b, d⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := ex
  exact ⟨by unfold SentE; rw [d0]; nofun, d1, d2, ids, l, q, fun u hu => (kn u hu).imp_right fun q => congrArg (·.1) q⟩
/-- Each key of such a sum is hot or has carried its tag. -/
theorem lp_parts {P : RProc K} {G sk} (so : Sound x) (hot : Hot x (x.1.name e.x.2)) (h : n ∈ dueAt x.1 (keyAt x e))
    {th w} (sl : SealedAt x P th w G sk) (en : x.1.name sk = n) : th = e.th ∧ P.i = e.i ∧ w = e.w ∧
      ∀ j ∈ G, Hot x (x.1.name (P.pk j)) ∨ (look x.1.priv (x.1.name (P.pk j), .vtag j P.i th w)).isSome := by
  obtain ⟨-, -, -, ids, l, q, kn⟩ := lp_due so h
  obtain ⟨r, r1, r2, r3⟩ := sl.name
  have nn := r3.symm.trans (en.trans q)
  injection nn with n1 n2 n3 n4 n5
  refine ⟨n1, n2, n3, fun j hj => ?_⟩
  obtain ⟨u, hu⟩ := em_zip_left r1 j hj
  rcases em_comp (r2 _ hu) with ⟨q, _⟩ | ⟨q, eu⟩
  · exact .inl (.ofVal q)
  · have := kn u (by rw [← n4, ← n5, em_zip_self]; exact (List.of_mem_zip hu).2)
    dsimp only at eu; rw [eu] at this
    rcases this with (⟨_, g⟩ | g) | g
    · dsimp only at g; rw [g] at q; cases q
    · exact .inr (by rw [n1, n2, n3]; exact g)
    · exact .inl (by rw [show x.1.name (P.pk j) = _ from g]; exact hot)
theorem lp_one (p : KN K → Prop) (h : ∀ n ∈ dueAt x.1 (keyAt x e), p n)
    (u : ∀ a ∈ dueAt x.1 (keyAt x e), ∀ b ∈ dueAt x.1 (keyAt x e), a = b) :
    dueAt x.1 (keyAt x e) = [] ∨ ∃ n, dueAt x.1 (keyAt x e) = [n] ∧ p n := by
  have nd := nodup_dueAt x.1 (keyAt x e)
  match q : dueAt x.1 (keyAt x e) with
  | [] => exact .inl rfl
  | [n] => exact .inr ⟨n, rfl, h n (q ▸ List.mem_cons_self)⟩
  | a :: b :: l =>
    rw [q] at u nd
    exact absurd (u a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)) fun t => (List.nodup_cons.1 nd).1 (t ▸ List.mem_cons_self)
/-- Why a secret may open. -/
def MayOpen (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (n : KN K) : Prop := Hot x n ∨ (∃ rid ∈ σ.burnt, ∃ k l h, n = .der k (.run rid l h)) ∨
  ∃ rid i a, SeedOf x σ n rid i a ∧ (rid ∈ σ.burnt ∨ Aud c s x σ rid i a)
structure Tagged (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (e : AK.Await) (y : SB K) (v : RW K) : Prop where
  inv : Inv0 c none s y σ v
  mono : Mono s x σ z s y σ v
  fix : Fix x y
  sent : SentE y e
  pend : y.1.pend = x.1.pend ∧ v.x.1.pend = z.x.1.pend
  vk : ∀ th i w ids l, (look y.1.opened (.vk th i w ids l)).isSome ↔
    (look x.1.opened (.vk th i w ids l)).isSome ∨ .vk th i w ids l ∈ dueAt x.1 (keyAt x e)
/-- The seals after a step that adds no name, message or link. -/
theorem lp_seals (I : Inv0 c none s x σ z) (M : Mono s x σ z s y σ v) (so : Sound y) (nm : y.1.names = x.1.names) (pd : y.1.pend = x.1.pend)
    (lk : y.1.link = x.1.link) (ex : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run →
      (look x.1.opened n).isSome ∨ MayOpen c s x σ n) : Seals c none s y σ := by
  have B := I.ground; have g := M.grow
  refine { recs := recs_keep I M rfl, vk := fun t i ids l h => I.vk t i ids l (nm ▸ h), pend := by rw [pd]; exact ⟨I.pend.1, pend_keep I M⟩
           waits := fun n P m hs ρ r o ne => ?_, fvk := fun r i ids l h => fvk_keep I M rfl r i ids l (nm ▸ h)
           link := by rw [lk]; exact link_keep I M, expo := fun n o => ?_, src := I.src.grow g lk, precs := precs_keep I M rfl
           pvk := fun t i ids l h => I.ps.vk t i ids l (nm ▸ h), ppend := by rw [pd]; exact ppend_keep I M }
  · rw [pd]; exact I.waits n P m hs ρ (reg_back I M (I.base.grow g so rfl) r r.entry) (lp_shut g o) ne
  · by_cases k : n.opens = some .seed ∨ n.opens = some .run
    · rcases ex n o k with q | q | q | ⟨rid, i, a, p, q⟩
      · exact expo_keep I M n q
      · exact .inl (q.grow g)
      · exact .inr ⟨fun _ => q, fun k => by obtain ⟨_, _, _, _, _, q⟩ := q; rw [q] at k; cases k⟩
      · obtain ⟨Q, d, t, e1, e2, e3⟩ := p.mono B M
        exact .inr ⟨fun k => (by rw [p.opens I] at k; cases k), fun _ => ⟨Q, rid, a, d, t, e2, e3, e1 ▸ q.imp id (M.aud B)⟩⟩
    · exact .inr ⟨fun q => absurd (.inr q) k, fun q => absurd (.inl q) k⟩
theorem lp_tag (I : Inv0 c none s x σ z) (hot : Hot x (x.1.name e.x.2)) (pr : isPair (x.1.name e.x.2) = true)
    (hp : ∀ n ∈ dueAt x.1 (keyAt x e), x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n))
    (ex : ∀ d ∈ x.1.pend, d.sk ∈ dueAt x.1 (keyAt x e) → ∀ a ∈ d.hs, ∀ n, Cls x.1 a n → n.opens = some .seed ∨ n.opens = some .run →
      MayOpen c s x σ n) :
    Tri c No (getBig e.call) (loc c.cd c.nk c.cm σ (getBig e.call)) x z fun _ y _ v => Tagged c s x σ z e y v := by
  refine ((Tri.vtag I.same I.sound _ _ _ _ _ hp).post (lp_post _ _)).mono (fun a y b v ⟨⟨_, st, o⟩, eL⟩ => ?_) fun _ _ d => d
  have M : Mono s x σ z s y σ v := fn_mono st σ.frecs
  have F : Fix x y := ⟨st.grow, o.names, eL⟩
  refine ⟨I.left M (.refl s) st.sound st.same rfl st.right (known_same I.ground M (.inl rfl))
    (lp_seals I M st.sound o.names o.pend.1 o.link fun n h k => (o.opened n h k).imp_right fun ⟨d, d1, d2, a, ha, cl⟩ => ex d d1 d2 a ha n cl k)
    fun k u h => (o.priv k u h).imp_right fun q => Hot.allowed (by rw [q]; exact hot.grow st.grow), M, F, ?_, o.pend, o.vk⟩
  have := o.sent
  unfold SentE keyAt; rw [F.name]; revert this pr
  cases x.1.name e.x.2 <;> intro pr a <;> first | exact a | cases pr

end E2E.AR
