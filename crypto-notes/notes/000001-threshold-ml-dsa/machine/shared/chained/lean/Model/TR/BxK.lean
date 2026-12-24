import Model.TR.BxJ
import Model.TR.TwA
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {α β : Type} {x : SB K}
attribute [local irreducible] unifT

def NoCoin : Prog Bytes Y α → Prop
  | .ret _ => True
  | .ask _ k => ∀ y, NoCoin (k y)
  | .coin .. => False
theorem NoCoin.bind {T : Prog Bytes Y α} {k : α → Prog Bytes Y β} (h : NoCoin T) (hk : ∀ a, NoCoin (k a)) : NoCoin (T.bind k) := by
  induction T with
  | ret x => exact hk x
  | ask x u ih => exact fun y => ih y (h y)
  | coin d u ih => exact h.elim
theorem post_hash (b : Bytes) : Post c (getY (.hash b)) x fun v y => look y.1.τ b = some v :=
  Post.ask trivial fun a y o => by
    obtain ⟨_, v, rfl, h, _⟩ := o
    refine Post.ret ?_
    rcases bx_lazy h with ⟨e, e'⟩ | ⟨_, e'⟩ <;> dsimp only at e' <;> rw [e']
    · exact e
    · exact bx_self
theorem post_liftB {T : Prog Bytes Y α} (h : NoCoin T) : Post c (liftB (K := K) T) x fun a y => Again T a y.1.τ := by
  induction T generalizing x with
  | ret a => exact Post.ret fun _ _ => Eqv.refl _
  | ask b k ih =>
    refine (post_hash b).bind fun v y e => ((ih v (h v)).and (Post.ev (AllQ.liftB (fun _ => trivial) _))).mono fun a y' ⟨p, ev⟩ τ' t f => ?_
    simp only [Prog.run, E_bind]
    rw [E_lazy_some (t _ _ (ev.1.tau _ _ e))]; exact p τ' t f
  | coin d k ih => exact h.elim
theorem nocoin_mu (k : Key) (m : Bytes) : NoCoin (muProg k m) := fun _ _ => trivial
theorem NoCoin.map {T : Prog Bytes Y α} (h : NoCoin T) (f : α → β) : NoCoin (T.map f) := h.bind fun _ => trivial
theorem nocoin_ask (b : Bytes) : NoCoin (askH b) := fun _ => trivial
theorem nocoin_askAll (l : List Bytes) : NoCoin (askAll l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (nocoin_ask _).bind fun _ => ih.map _
theorem nocoin_pickSeed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) : NoCoin (pickSeed E A μ ψ l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (nocoin_ask _).bind fun _ => (nocoin_askAll _).bind fun _ => ih.map _
theorem nocoin_picksOf (E : Env) (A : Mat) (R : Par) (cs wh μ ψ I) : NoCoin (picksOf E A R cs wh μ ψ I) := (nocoin_pickSeed ..).map _
theorem nocoin_encResp (a : List FP) (b : List Fq) : NoCoin (encRespProg a b) := (nocoin_askAll _).map _
attribute [local irreducible] encRespProg in
theorem nocoin_encResps (o key : Sec) (I : List Nat) (l : List (Sig.NP Int × Nat)) : NoCoin (encRespsProg o key I l) := by
  induction l with
  | nil => trivial
  | cons x l ih => unfold encRespsProg; exact NoCoin.bind (nocoin_encResp _ _) fun _ => NoCoin.map ih _
theorem liftB_bind (T : Prog Bytes Y α) (k : α → Prog Bytes Y β) : liftB (K := K) (T.bind k) = (liftB T).bind fun a => liftB (k a) := by
  induction T with
  | ret a => rfl
  | ask b u ih =>
    show Prog.ask _ _ = Prog.ask _ _
    congr 1; funext a; cases a <;> first | exact ih _ | exact congrArg (Prog.coin _) (funext fun e => e.elim)
  | coin d u ih => exact congrArg _ (funext ih)
attribute [local irreducible] encRespProg in
theorem rlocks_eq (P : RProc K) (I : List Nat) (l : List (Sig.NP Int × Nat)) :
    rlocks P I l = liftB (encRespsProg P.out P.share.sec I l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold encRespsProg; rw [liftB_bind]
    show (liftB _).bind (fun b => (rlocks P I l).map (b :: ·)) = _
    rw [ih]; congr 1; funext b; unfold Prog.map; rw [liftB_bind]; rfl

theorem keyPlaces_nodup {R : Par} (ok : R.Ok) (i : Id) : (keyPlaces R i).Nodup := by
  have h := places_nodup ok
  have h' := List.nodup_append.1 h
  unfold keyPlaces; split
  · exact List.nodup_nil
  · exact h'.1.filter _
  · split
    · exact h'.2.1
    · exact h.filter _
theorem find_zip {ε : Type} {g : ε → Id} : ∀ {l : List ε} {new : List (Id × Nat)}, new.length = l.length → (l.map g).Nodup →
    (∀ e ∈ l.zip new, e.2.1 = g e.1) → (∀ e ∈ l, ∃ k, (e, k) ∈ l.zip new ∧ new.find? (·.1 = g e) = some k) ∧
      ∀ j, j ∉ l.map g → new.find? (·.1 = j) = none
  | [], [], _, _, _ => ⟨fun _ h => (by cases h), fun _ _ => rfl⟩
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | a :: l, b :: new, h, nd, hz => by
    rw [List.map_cons, List.nodup_cons] at nd
    have hb : b.1 = g a := hz (a, b) List.mem_cons_self
    obtain ⟨i1, i2⟩ := find_zip (l := l) (new := new) (by simpa using h) nd.2 fun e he => hz e (List.mem_cons_of_mem _ he)
    refine ⟨fun e he => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨b, List.mem_cons_self, by simp [hb]⟩
      · obtain ⟨k, k1, k2⟩ := i1 e he
        have : g a ≠ g e := fun q => nd.1 (q ▸ List.mem_map_of_mem he)
        exact ⟨k, List.mem_cons_of_mem _ k1, by simp [List.find?_cons, hb, this, k2]⟩
    · rw [List.map_cons, List.mem_cons, _root_.not_or] at hj
      simp [List.find?_cons, hb, Ne.symm hj.1, i2 j hj.2]
theorem zip_fst {l : List Id} {rk : List (Id × Nat)} (h : rk.length = l.length) (hz : ∀ e ∈ l.zip rk, e.2.1 = e.1) : rk.map (·.1) = l := by
  induction l generalizing rk with
  | nil => cases rk with
    | nil => rfl
    | cons => cases h
  | cons a l ih => cases rk with
    | nil => cases h
    | cons b rk => rw [List.map_cons, ih (by simpa using h) fun e he => hz e (List.mem_cons_of_mem _ he), hz (a, b) List.mem_cons_self]
theorem zip_of_mem {ε δ : Type} {l : List ε} {r : List δ} (h : r.length = l.length) :
    (∀ b ∈ r, ∃ a, (a, b) ∈ l.zip r) ∧ ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip r := by
  refine ⟨fun b hb => ?_, fun a ha => ?_⟩
  · rw [← List.map_snd_zip (Nat.le_of_eq h)] at hb; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb; exact ⟨e.1, he⟩
  · rw [← List.map_fst_zip (Nat.le_of_eq h.symm)] at ha; obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact ⟨e.2, he⟩
theorem post_keysUp {s : RWorld K} {P : RProc K} {ns : Id → Y} {cts : Id → K.CT} {rc : List Y} (so : Sound x) (st : Static c s x P) :
    Post c (keysUp c.U c.cap s P ns cts rc) x fun u y => ∀ rid th pk rk, u = some (rid, th, pk, rk) →
      KeysUp c y P ns cts rc rid th pk rk ∧ (rid ∈ s.rids ∨ s.rids.length < c.cap.run) := by
  unfold keysUp
  have eh : ∀ q : PCall, AllQ Easy (hashP (K := K) q) := fun q => AllQ.hashP trivial
  refine Post.bindG so (AllQ.each fun _ _ => .note trivial) (Post.each (I := fun a _ y => a ∈ y.1.seen) (fun _ => .note trivial)
    (fun _ _ _ _ h g => g.seen _ h) (fun _ => True) (fun _ _ _ _ => trivial)
    _ so trivial fun a _ y _ _ => Post.ask trivial fun _ _ o => Post.ret o.2.2.2.1) fun l x1 p1 g1 s1 => ?_
  refine Post.bindG s1 (.getBig trivial) (Post.roKey _ rfl) fun v x2 p3 g2 s2 => ?_
  split
  · exact Post.ret fun _ _ _ _ e => by cases e
  rename_i h1
  have h1 := Classical.not_not.1 h1
  refine Post.bindG s2 (eh _) (Post.hashP _) fun rid x3 p2 g3 s3 => ?_
  split
  · exact Post.fail
  rename_i h2
  refine Post.bindG s3 (eh _) (Post.hashP _) fun th x4 p4 g4 s4 => Post.bindG s4 (eh _) (Post.hashP _) fun tk x5 p5 g5 s5 => ?_
  have G5 := (((g1.trans g2).trans g3).trans g4).trans g5
  have e1 : ∀ e : Id × K.CT × Nat, AllQ Easy ((getH (.dec P.p (cts e.1))).bind fun b => (getH (.pair e.2.2 b P.i e.1
      (if P.hd.kind = .keygen then .inl P.hd.desc else .inr tk) (if P.i < e.1 then e.2.1 else cts e.1)
      (if P.i < e.1 then cts e.1 else e.2.1))).map fun k => (e.1, k)) := fun _ => (AllQ.getH trivial).bind fun _ => (AllQ.getH trivial).map _
  refine Post.bindG s5 (AllQ.each fun e _ => e1 e) (Post.each (I := fun (e : Id × K.CT × Nat) (k : Id × Nat) y => e.2.2 < y.1.names.length ∧ k.1 = e.1 ∧
      k.2 < y.1.names.length ∧ ∃ n, DecAt y P.p (cts e.1) n ∧ PairN y (y.1.name e.2.2) n P.i e.1
        (if P.hd.kind = .keygen then .inl P.hd.desc else .inr tk) (if P.i < e.1 then e.2.1 else cts e.1)
        (if P.i < e.1 then cts e.1 else e.2.1) (y.1.name k.2)) e1
    (fun e k y y' ⟨a0, a1, a2, n, a3, a4⟩ g => ⟨g.lt a0, a1, g.lt a2, n, g.dec _ _ _ a3, by rw [g.name a0, g.name a2]; exact a4.grow g⟩)
    (fun y => ∀ e ∈ P.cts, e.2.2 < y.1.names.length) (fun _ _ h g e he => g.lt (h e he)) _ s5 (fun e he => G5.lt (st.cts_lt e he))
    fun e he y sy hy => ?_) fun new x6 p6 g6 s6 => ?_
  · refine Post.bindG sy (.getH trivial) (Post.getH (Q := fun b y' => b < y'.1.names.length ∧ DecAt y' P.p (cts e.1) (y'.1.name b)) trivial fun b y' o => ?_)
      fun b y1 q1 k1 _ => (Post.getH ?_ fun k y2 o => ?_).map fun _ _ q => q
    · obtain ⟨_, n, g, e', q, _⟩ := o; cases e'; exact ⟨g.lt, g.name ▸ q sy⟩
    · trivial
    · obtain ⟨ev, n, g, e', q, _⟩ := o; cases e'
      exact ⟨ev.1.lt (k1.lt (hy e he)), rfl, g.lt, _, ev.1.dec _ _ _ q1.2, by rw [ev.1.name (k1.lt (hy e he)), g.name]; exact q⟩
  obtain ⟨f1, f2⟩ := find_zip (g := fun e : Id × K.CT × Nat => e.1) p6.1 (st.cts_places ▸ keyPlaces_nodup st.ok P.i) fun e he => (p6.2 e he).2.1
  rw [st.cts_places] at f2
  generalize hpk : (fun j => ((new.find? fun x => x.1 = j).map (·.2)).getD (P.pk j)) = pk
  have n1 : ∀ e ∈ P.cts, ∃ k, (e, k) ∈ P.cts.zip new ∧ pk e.1 = k.2 := fun e he => by
    obtain ⟨k, a, b⟩ := f1 e he; exact ⟨k, a, by rw [← hpk]; simp only [b]; rfl⟩
  have n2 : ∀ j, j ∉ keyPlaces (c.U.par P.hd) P.i → pk j = P.pk j := fun j hj => by rw [← hpk]; simp only [f2 j hj]; rfl
  have lt : ∀ j ∈ partners (c.U.par P.hd) P.i, pk j < x6.1.names.length := fun j hj => by
    by_cases k : j ∈ keyPlaces (c.U.par P.hd) P.i
    · rw [← st.cts_places] at k
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 k
      obtain ⟨k, a, b⟩ := n1 e he; rw [b]; exact (p6.2 _ a).2.2.1
    · rw [n2 j k]; exact (G5.trans g6).lt (st.pk_lt j (partners_others hj) k)
  have hpk' : ∀ j, ((new.find? fun x => x.1 = j).map (·.2)).getD (P.pk j) = pk j := fun j => congrFun hpk j
  simp only [hpk']
  have e2 : ∀ j, AllQ Easy ((getH (K := K) (.derive (pk j) (.run rid (lo P.i j) (hi P.i j)))).map fun k => (j, k)) :=
    fun _ => (AllQ.getH trivial).map _
  refine ((Post.each (I := fun j (k : Id × Nat) y => pk j < y.1.names.length ∧ k.1 = j ∧ k.2 < y.1.names.length ∧
      DerN y (y.1.name (pk j)) (.run rid (lo P.i j) (hi P.i j)) (y.1.name k.2)) e2
    (fun j k y y' ⟨a0, a1, a2, a3⟩ g => ⟨g.lt a0, a1, g.lt a2, by rw [g.name a0, g.name a2]; exact a3.grow g⟩)
    (fun y => ∀ j ∈ partners (c.U.par P.hd) P.i, pk j < y.1.names.length) (fun _ _ h g e he => g.lt (h e he)) _ s6 lt
    fun j hj y sy hy => ((post_derive rfl fun _ _ _ _ e => by cases e).and (Post.ev (.getH trivial))).map fun d y' ⟨⟨a, b, _⟩, ev⟩ =>
      ⟨ev.1.lt (hy j hj), rfl, a, by rw [ev.1.name (hy j hj)]; exact b⟩).and (Post.ev (AllQ.each fun j _ => e2 j))).map fun rk x7 ⟨p7, ev⟩ rid' th' pk' rk' e => ?_
  cases e
  have g7 := ev.1
  refine ⟨⟨fun j hj => ?_, ((((g4.trans g5).trans g6).trans g7).hs p2), ⟨v, ((((g3.trans g4).trans g5).trans g6).trans g7).ro _ _ p3, h1.2.1⟩,
    h1.1, h1.2.2, ((g5.trans g6).trans g7).hs p4, ⟨tk, (g6.trans g7).hs p5, fun e he => ?_⟩, n2, zip_fst p7.1 fun e he => (p7.2 e he).2.1,
    fun e he => ?_⟩, Classical.byContradiction fun q => h2 ⟨fun a => q (.inl a), Nat.le_of_not_lt fun a => q (.inr a)⟩⟩
  · obtain ⟨b, hb⟩ := (zip_of_mem p1.1).2 _ (List.mem_map_of_mem (f := ns) hj)
    exact ((((((g2.trans g3).trans g4).trans g5).trans g6).trans g7).seen _ (p1.2 _ hb))
  · obtain ⟨k, a, b⟩ := n1 e he
    obtain ⟨a0, _, a2, n, a3, a4⟩ := p6.2 _ a
    exact ⟨b ▸ g7.lt a2, n, g7.dec _ _ _ a3, by rw [b, g7.name a0, g7.name a2]; exact a4.grow g7⟩
  · obtain ⟨j, hj⟩ := (zip_of_mem p7.1).1 e he
    obtain ⟨_, a1, a2, a3⟩ := p7.2 _ hj
    exact ⟨a2, by dsimp only at a1 a3; rw [a1]; exact a3⟩

theorem allQ_keysUp (U : Setup) (cap : Caps) (s : RWorld K) (P : RProc K) (ns cts rc) :
    AllQ Plain (keysUp U cap s P ns cts rc) ∧ AllQ Dry (keysUp U cap s P ns cts rc) := by
  have h : AllQ (fun q => Plain q ∧ Dry q) (keysUp U cap s P ns cts rc) := by
    unfold keysUp
    refine (AllQ.each fun _ _ => .note ⟨trivial, trivial⟩).bind fun _ => (AllQ.getBig ⟨rfl, rfl⟩).bind fun _ => ?_
    split
    · trivial
    refine (AllQ.hashP ⟨rfl, trivial⟩).bind fun _ => ?_
    split
    · exact .fail
    · exact (AllQ.hashP ⟨rfl, trivial⟩).bind fun _ => (AllQ.hashP ⟨rfl, trivial⟩).bind fun _ =>
        (AllQ.each fun _ _ => (AllQ.getH ⟨trivial, trivial⟩).bind fun _ => (AllQ.getH ⟨trivial, trivial⟩).map _).bind fun _ =>
        (AllQ.each fun _ _ => (AllQ.getH ⟨rfl, rfl⟩).map _).map _
  exact ⟨h.mono fun _ q => q.1, h.mono fun _ q => q.2⟩
theorem allQ_binds (U : Setup) (P : RProc K) (rid th : Y) (rk) : AllQ Plain (binds U P rid th rk) := by
  unfold binds
  refine (AllQ.each fun _ _ => .getH ?_).bind fun _ => (AllQ.each fun _ _ => (AllQ.getBig ?_).map _).bind fun _ =>
    (AllQ.each fun _ _ => (AllQ.getBig ?_).map _).map _ <;> exact rfl
theorem allQ_tagHashes (P : RProc K) (y : Y) (w : Wt) (G : List Id) : AllQ Plain (tagHashes P y w G) := by
  unfold tagHashes
  refine AllQ.each fun _ _ => (AllQ.getH ?_).bind fun _ => (AllQ.getBig ?_).map _ <;> exact rfl
theorem post_binds {P : RProc K} {rid th : Y} {rk : List (Id × Nat)} (so : Sound x) (hv : P.sv < x.1.names.length)
    (hn : isVal (x.1.name P.sv) = false) : Post c (binds c.U P rid th rk) x fun b y => Seeds c y P th b.1 := by
  unfold binds
  refine (Post.each (I := fun n d y => P.sv < y.1.names.length ∧ d < y.1.names.length ∧ y.1.name d = .der (y.1.name P.sv) (.seed th P.i n))
    (f := fun n => getH (.derive P.sv (.seed th P.i n))) (fun _ => .getH trivial) (fun n d y y' ⟨a0, a1, a2⟩ g => ⟨g.lt a0, g.lt a1, by rw [g.name a0, g.name a1]; exact a2⟩)
    (fun y => P.sv < y.1.names.length ∧ isVal (y.1.name P.sv) = false) (fun _ _ h g => ⟨g.lt h.1, by rw [g.name h.1]; exact h.2⟩) _ so ⟨hv, hn⟩
    fun n _ y _ hy => ((post_derive rfl fun _ _ _ _ e => by cases e).and (Post.ev (.getH trivial))).mono fun d y' ⟨⟨a, b, _⟩, ev⟩ =>
      ⟨ev.1.lt hy.1, a, by rw [ev.1.name hy.1]; exact b.sec hy.2⟩).bind fun seeds y ⟨p1, p2⟩ => ?_
  have sd : ∀ y', Grow y y' → Seeds c y' P th seeds := fun y' g => by
    refine ⟨by rw [p1]; split <;> simp, fun n a h => ?_⟩
    have hl := (List.getElem?_eq_some_iff.1 h).1
    have m : (n, a) ∈ (if P.hd.kind = .batch ∧ P.i ∈ (c.U.par P.hd).D then List.range (nPairs (c.U.par P.hd)) else []).zip seeds :=
      List.mem_iff_getElem?.2 ⟨n, by
        rw [List.getElem?_zip_eq_some]; refine ⟨?_, h⟩
        rw [p1] at hl; revert hl; split <;> intro hl
        · exact List.getElem?_range (by simpa using hl)
        · cases hl⟩
    obtain ⟨a0, a1, a2⟩ := p2 _ m
    exact ⟨g.lt a1, by rw [g.name a0, g.name a1]; exact a2⟩
  refine (Post.ev (AllQ.each fun _ _ => (AllQ.getBig ?_).map _)).bind fun hs y1 e1 =>
    (Post.ev (AllQ.each fun _ _ => (AllQ.getBig ?_).map _)).map fun hr y2 e2 => sd y2 (e1.1.trans e2.1) <;> trivial

end E2E.TR
