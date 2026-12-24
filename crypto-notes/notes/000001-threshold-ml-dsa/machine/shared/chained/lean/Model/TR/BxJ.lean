import Model.TR.BxI
set_option linter.unusedSimpArgs false
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {α β : Type} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT

theorem bx_via_bind {Q A Q' A' τ : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → Prog Q A β) (t : τ) :
    (T.bind k).via impl t = (T.via impl t).bind fun r => (k r.1).via impl r.2 := by
  have as : ∀ {γ δ ε : Type} (P : Prog Q' A' γ) (f : γ → Prog Q' A' δ) (g : δ → Prog Q' A' ε),
      (P.bind f).bind g = P.bind fun a => (f a).bind g := fun P f g => by
    induction P with
    | ret a => rfl
    | ask q u ih => exact congrArg _ (funext ih)
    | coin d u ih => exact congrArg _ (funext ih)
  induction T generalizing t with
  | ret a => rfl
  | ask q u ih => simp only [Prog.bind, Prog.via, as]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d u ih => exact congrArg _ (funext fun b => ih b t)
theorem loc_bind (T : BP K α) (k : α → BP K β) :
    loc c.cd c.nk c.cm σ (T.bind k) = (loc c.cd c.nk c.cm σ T).bind fun a => loc c.cd c.nk c.cm σ (k a) :=
  funext fun x => bx_via_bind _ T k x
theorem Gives.name {y : SB K} {n : KN K} (g : Gives x y n) : y.1.name x.1.names.length = n := by simp [ISt.name, g.2]
theorem Gives.lt {y : SB K} {n : KN K} (g : Gives x y n) : x.1.names.length < y.1.names.length := by simp [g.2]
theorem post_derive {h : Nat} {u : KCall K} (ho : noOwn u = true) (hv : ∀ i j th w, u ≠ .vtag i j th w) :
    Post c (getH (.derive h u)) x fun d y => d < y.1.names.length ∧ DerN y (x.1.name h) u (y.1.name d) ∧ y.1.priv = x.1.priv :=
  Post.getH trivial fun d y o => by
    obtain ⟨_, n, g, e, _, _, q⟩ := o; cases e; exact ⟨g.lt, g.name ▸ (q ho).2 hv, (q ho).1⟩
theorem DerN.sec {n u : KN K} {q : KCall K} (hv : isVal n = false) (h : DerN x n q u) : u = .der n q := by
  cases n <;> first | exact h | cases hv
theorem Out.plainP {y : SB K} {q : BQ K} {a : BA K} (o : Out x q a y) (hq : Plain q) (so : Sound x) :
    NewP x y fun k => hid k.2 = false ∧ ∀ i j th w, k.2 ≠ .vtag i j th w := by
  have ow : ∀ {n u}, hid u = false → NewO x y n u → isVal n = true → NewP x y fun k => hid k.2 = false ∧ ∀ i j th w, k.2 ≠ .vtag i j th w :=
    fun {n u} hu N hv => N.1.mono fun k q => by
      obtain ⟨_, a, b⟩ := q.2 hv so
      refine ⟨by rw [q.1, gkey_snd]; exact hu, fun _ _ _ _ e => ?_⟩
      rw [e] at a; rcases (opens_cases b).2 with d | d | d <;> (rw [d] at a; cases a)
  by_cases d : Dry q
  · exact .of_eq (o.priv d) _
  obtain ⟨_, o⟩ := o
  cases q with
  | ro u =>
    obtain ⟨_, _, _, _, o⟩ := o
    cases u with | pub => exact absurd trivial d | key => exact ow hq o.2 rfl
  | derive h u =>
    obtain ⟨_, _, _, _, N, _⟩ := o
    exact N.1.mono fun k e => ⟨by rw [e.1, gkey_snd]; exact hq, fun _ _ _ _ q => d (by rw [e.1, gkey_snd] at q; rw [q]; rfl)⟩
  | check h u => exact o.2.2.1.1.mono fun k e => ⟨by rw [e.1, gkey_snd]; exact hq, fun _ _ _ _ q => d (by rw [e.1, gkey_snd] at q; rw [q]; rfl)⟩
  | eval h u =>
    obtain ⟨_, _, _, _, _, N⟩ := o
    refine N.1.mono fun k e => ?_
    rw [e.1, gkey_snd]; cases u <;> first | exact hq.elim | exact ⟨hq, fun _ _ _ _ q => by cases q⟩
  | vkey => exact hq.elim
  | «seal» => exact hq.elim
  | _ => exact absurd trivial d
theorem tri_loc' {D} {T : BP K α} (hT : AllQ Plain T) (hs : Same x z) (so : Sound x) :
    Tri c D T (loc c.cd c.nk c.cm σ T) x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known ∧
      NewP x y fun k => hid k.2 = false ∧ ∀ i j th w, k.2 ≠ .vtag i j th w :=
  ((tri_loc hT hs so).post (Post.inv hT (fun _ => Plain.easy)
    (fun y => Sound y ∧ NewP x y fun k => hid k.2 = false ∧ ∀ i j th w, k.2 ≠ .vtag i j th w) ⟨so, .of_eq rfl _⟩
    fun _ _ _ _ h p o => ⟨o.1.2 h.1, h.2.trans (o.plainP p h.1)⟩)).mono (fun _ _ _ _ q => ⟨q.1.1, q.1.2.1, q.1.2.2, q.2.2⟩) fun _ _ q => q
theorem runR_look {T' : M K β} {k : GK K} {φ : Big → β} (hr : readable k = false) (hk : k ∈ z.used → k ∈ z.known)
    (e : T' z.x = ((look' k).bind fun v => .ret (φ v)) z.x) (g : β × RW K → Rat) :
    (runR c T' z).E g = (lzG z.Γ k).E fun r => g (φ r.1, { z with known := k :: z.known, Γ := r.2 }) := by
  simp only [runR, e, look', hr, Bool.false_eq_true, if_false, M.bind, free, gam, M.ret, Prog.bind, Prog.via, implG,
    if_neg (fun a : k ∈ z.used ∧ k ∉ z.known => a.2 (hk a.1)), List.mem_cons, true_or, or_true, if_true, Prog.run, E_map, E_bind, E_pure]
theorem tri_roAsk {D} (b : Bytes) {u : KCall K} (hu : hid u = true) (hs : Same x z) (so : Sound x)
    (hk : ∀ k ∈ z.used, (look x.1.opened k.1).isSome → k ∈ z.known) :
    Tri c D (.ask (.ro (.key b u)) .ret) (fun x => locImpl c.cd c.nk c.cm σ.shown x (.ro (.key b u))) x z
      fun a y a' z' => a' = a ∧ Both x z y z' := fun f g H _ _ _ => by
  have eo : z.x.1.owner b u = x.1.owner b u := by rw [hs.eq]; rfl
  cases ho : x.1.owner b u with
  | none =>
    rw [ask_E, ro_peek hu ho, runR_coin (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.ro (.key b u))) (d := c.st K z.x (.ro (.key b u)))
      (by simp only [locImpl]; rw [if_neg fun q => by rw [eo, ho] at q; cases q.2]; rfl), ro_peek hu (eo.trans ho)]
    exact H (_, x) (_, z) ⟨rfl, .refl hs so⟩
  | some n₀ =>
  rw [ask_E, ro_law hu ho]
  have e : locImpl c.cd c.nk c.cm σ.shown z.x (.ro (.key b u)) = ((look' (gkey x.1 (.val b) u)).bind fun v => .ret (.big v)) z.x := by
    simp only [locImpl, hu, eo, ho, Option.isSome_some, and_self, if_true, hs.gkey]
  cases r : readable (gkey x.1 (.val b) u) with
  | true =>
    rw [runR_gam (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.ro (.key b u))) (k := gkey x.1 (.val b) u) (φ := .big) (.inl r)
      (by rw [e, look', if_pos r]), gkey_eta]
    exact hid_le hs so hu (place_gkey _ _) _ _ fun v y Γ B _ _ => H (_, y) (_, _) ⟨rfl, B⟩
  | false =>
    have op : (look x.1.opened (gkey x.1 (.val b) u).1).isSome := by
      cases o : x.1.owner b u with
      | none => simp [gkey, o, readable, isVal] at r
      | some n => simp only [gkey, o, Option.getD_some]; rw [(so.own _ (owner_some o).1).1]; rfl
    rw [runR_look (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.ro (.key b u))) (φ := .big) r (fun a => hk _ a op) e]
    generalize hg : gkey x.1 (.val b) u = k at op
    have e2 : k = (k.1, u) := by rw [← hg]; exact gkey_eta ..
    have pl : Place x k.1 u := by rw [← hg]; exact place_gkey _ _
    refine Rat.le_trans (hid_le hs so hu pl _ (fun r => g (.big r.1, { z with known := k :: z.known, Γ := r.2 })) fun v y Γ B _ _ =>
      H (_, y) (_, _) ⟨rfl, { B with
        same := ⟨B.same.tau, B.same.rest, B.same.pend, B.same.fail, B.same.gam⟩
        known := ⟨fun _ a => List.mem_cons_of_mem _ a, fun k' a => (List.mem_cons.1 a).elim (fun q => .inr (q ▸ op)) .inl⟩ }⟩) ?_
    rw [← e2]; exact Rat.le_refl
theorem tri_ro {D} (q : Call K) (hs : Same x z) (so : Sound x) (hk : ∀ k ∈ z.used, (look x.1.opened k.1).isSome → k ∈ z.known) :
    Tri c D (getBig (.ro q)) (loc c.cd c.nk c.cm σ (getBig (.ro q))) x z fun a y b z' => b = a ∧ Both x z y z' ∧
      NewP x y fun k => (look x.1.opened k.1).isSome ∧ k.1.opens = k.2.kind ∧ k.1.opens ≠ none := by
  have p : Post c (getBig (.ro q)) x fun _ y => NewP x y (Owned x.1) := Post.getBig trivial fun _ y o => by
    obtain ⟨_, _, _, _, _, o⟩ := o
    cases q with | pub => exact .of_eq o.2 _ | key => exact o.2.1.mono fun _ e => e.2 rfl so
  refine Tri.mono (Q := fun a y b z' => (b = a ∧ Both x z y z') ∧ NewP x y (Owned x.1)) (Tri.post ?_ p) (fun _ _ _ _ q => ⟨q.1.1, q.1.2, q.2⟩)
    fun _ _ q => q
  cases hq : hidC q with
  | false => exact (tri_loc (AllQ.getBig (p := Plain) (q := .ro q) hq) hs so).mono (fun _ _ _ _ q => ⟨q.1, q.2.1⟩) fun _ _ q => q
  | true =>
    cases q with
    | pub => cases hq
    | key b u =>
      exact Tri.bind (T := .ask _ .ret) (k' := fun a => loc c.cd c.nk c.cm σ (match a with | .big b => .ret b | _ => Prog.fail))
        (tri_roAsk b hq hs so hk) fun a y b v ⟨q, B⟩ => by subst q; cases b <;> first | exact Tri.fail | exact Tri.ret ⟨rfl, B⟩

theorem tri_newOm {D} {P : RProc K} {rid th : Y} {r : Nat} {wd : Word} (hs : Same x z) (so : Sound x)
    (hv : P.sv < x.1.names.length) (hn : isVal (x.1.name P.sv) = false) (hd : ∀ d ∈ P.seeds, isVal (x.1.name d) = false) :
    Tri c D (newOm P rid th r wd) (loc c.cd c.nk c.cm σ (newSeed (eraseP P) th r)) x z fun ω y sd z' => Both x z y z' ∧
      z'.known = z.known ∧ Drawn y.1 P rid th r wd sd ω ∧ NewP x y fun k => NoTag k.2 := by
  rw [show newSeed (eraseP P) th r = newSeed P th r from rfl]
  unfold newOm newSeed Drawn
  by_cases h2 : P.hd.kind = Kind.keygen ∧ r = 21
  · simp only [if_pos h2]
    unfold Prog.map; rw [loc_bind]
    refine Tri.bind ((tri_loc (AllQ.getH (q := .derive P.sv (.seed th P.i 0)) rfl) hs so).post (post_derive rfl fun _ _ _ _ e => by cases e))
      fun d y d' v ⟨⟨e1, B, ek⟩, p1, p2, p3⟩ => ?_
    subst e1
    have e2 := p2.sec hn
    refine Tri.bindL (((tri_ghost (AllQ.getBig ⟨_, _, rfl, rfl⟩) B.same B.sound).post (post_eval (h := d') (u := .wide) trivial)).post
      (Post.newP (A := NoTag) (AllQ.getBig (.inr ⟨trivial, _, _, rfl, rfl, fun _ _ _ _ _ e => by cases e⟩)))) fun b y' v' q => ?_
    obtain ⟨⟨⟨B', _, q1, q2⟩, q3, _⟩, q5⟩ := q
    have nm : ∀ a, y'.1.name a = y.1.name a := fun a => by simp only [ISt.name, q2]
    refine Tri.ret ⟨B.trans B', q1.trans ek, ⟨d', b, rfl, q2 ▸ p1, by rw [nm, nm, e2, B.grow.name hv], ?_, rfl⟩, (NewP.of_eq p3 _).trans q5⟩
    rw [nm]; exact (ans_sec _ (by rw [e2]; rfl) _).symm.trans q3
  · simp only [if_neg h2]
    have no : Tri c D (.ret P.ω) (loc c.cd c.nk c.cm σ (.ret none)) x z fun ω y (sd : Option Nat) z' => Both x z y z' ∧
        z'.known = z.known ∧ (sd = none ∧ ω = P.ω) ∧ NewP x y fun k => NoTag k.2 := Tri.ret ⟨.refl hs so, rfl, ⟨rfl, rfl⟩, .of_eq rfl _⟩
    cases wd with
    | salt b =>
      dsimp only
      by_cases h1 : P.hd.kind = Kind.batch ∧ r = 0
      · simp only [if_pos h1]
        refine Tri.bindL (((tri_ghost (AllQ.each fun a _ => .getBig ⟨_, _, rfl, rfl⟩) hs so).post
          (post_evals' (fun a : Nat × Nat => a.1) (fun a => .dither rid b P.i a.2) _ fun _ _ => rfl)).post
          (Post.newP (A := NoTag) (AllQ.each fun a _ => .getBig (.inr ⟨trivial, _, _, rfl, rfl, fun _ _ _ _ _ e => by cases e⟩))))
          fun bs y v q => ?_
        obtain ⟨⟨⟨B, _, q1, q2⟩, q3, q4, _⟩, q5⟩ := q
        refine Tri.ret ⟨B, q1, ⟨rfl, bs, rfl, by simpa using q3, fun a d u ha hu => ?_⟩, q5⟩
        have m : ((d, a), u) ∈ P.seeds.zipIdx.zip bs := List.mem_iff_getElem?.2 ⟨a, by
          rw [List.getElem?_zip_eq_some]; exact ⟨by simp [ha], hu⟩⟩
        rw [show y.1.name d = x.1.name d by simp only [ISt.name, q2]]
        exact (ans_sec _ (hd d (List.mem_of_getElem? ha)) _).symm.trans (q4 _ m)
      · simp only [if_neg h1]; exact no
    | _ => exact no

theorem tri_check1 {D} {h : Nat} {nm i j th v} {tag : Bytes} (hs : Same x z) (so : Sound x)
    (h1 : ∀ k ∈ σ.shown, (valAt x.1 k.1 k.2).isSome)
    (h2 : (look x.1.priv (x.1.name h, .echo nm i j th v)).isSome → (x.1.name h, .echo nm i j th v) ∈ σ.shown) :
    Tri c D (.ask (.check h (.echo nm i j th v) 32 tag) .ret) (fun x => locImpl c.cd c.nk c.cm σ.shown x (.check h (.echo nm i j th v) 32 tag))
      x z fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known := fun f g H _ _ _ => by
  rw [ask_E]
  by_cases hc : isVal (x.1.name h) = true ∨ (x.1.name h, KCall.echo nm i j th v) ∈ σ.shown
  · rw [runR_gam (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.check h (.echo nm i j th v) 32 tag))
      (k := (x.1.name h, .echo nm i j th v)) (φ := fun u => .bit (decide (tag = u.take 32))) (.inl (by simp [readable]))
      (by simp only [locImpl, hid, _root_.not_true, if_false, hs.name, hc, if_true])]
    refine Rat.le_trans ?_ (hid_le hs so rfl (fun b _ => owner_no rfl b) (fun u y => f (.bit (decide (tag = u.take 32)), y)) _ fun u y Γ B _ _ => H (_, y) (_, _) ⟨rfl, B, rfl⟩)
    cases hv : isVal (x.1.name h) with
    | true =>
      obtain ⟨b, e⟩ : ∃ b, x.1.name h = .val b := by revert hv; cases x.1.name h <;> intro hv <;> first | exact ⟨_, rfl⟩ | cases hv
      rw [check_law rfl e, e, gkey_no _ _ rfl]; exact Rat.le_refl
    | false =>
      have e : valAt x.1 (x.1.name h) (.echo nm i j th v) = look x.1.priv (x.1.name h, .echo nm i j th v) := by
        revert hv; cases x.1.name h <;> intro hv <;> first | rfl | cases hv
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h1 _ (hc.resolve_left (by simp [hv])))
      rw [check_law' hv]; unfold hidE; rw [hu, ← e, hu]; exact Rat.le_refl
  · have hv : isVal (x.1.name h) = false := by simpa using fun q => hc (.inl q)
    have e : look x.1.priv (x.1.name h, .echo nm i j th v) = none := by
      cases q : look x.1.priv (x.1.name h, .echo nm i j th v) with
      | none => rfl
      | some u => exact absurd (.inr (h2 (by rw [q]; rfl))) hc
    rw [check_law' hv, e]
    have : (runR c (fun x => locImpl c.cd c.nk c.cm σ.shown x (.check h (.echo nm i j th v) 32 tag)) z).E g = g (.bit false, z) := by
      simp only [runR, locImpl, hid, _root_.not_true, if_false, hs.name, hc, Prog.via, Prog.run, E_map, E_pure]
    rw [this]; exact H (_, x) (_, z) ⟨rfl, .refl hs so, rfl⟩
theorem post_check {h n : Nat} {u : KCall K} {tag : Bytes} (hu : noOwn u = true) : Post c (getBit (.check h u n tag)) x fun t y =>
    y.1.priv = x.1.priv ∧ y.1.names = x.1.names ∧ (t = true → ∃ v, tag = v.take n ∧ valAt y.1 (x.1.name h) u = some v) :=
  Post.getBit trivial fun t y o => by
    have p := o.priv (q := .check h u n tag) hu
    obtain ⟨_, _, e, _, _, t', e', q⟩ := o; cases e'
    exact ⟨p, e, fun a => let ⟨v, b, d⟩ := q a; ⟨v, b, (ans_no _ _ hu).symm.trans d⟩⟩
theorem tri_checkL {D} {pk : Id → Nat} {i : Id} {th : Y} {nm : Tn} {e : Id → Vec} {tags : Id → Bytes} (l : List Id) (hs : Same x z)
    (so : Sound x) (h1 : ∀ k ∈ σ.shown, (valAt x.1 k.1 k.2).isSome)
    (h2 : ∀ j ∈ l, (look x.1.priv (x.1.name (pk j), .echo nm j i th (e j))).isSome → (x.1.name (pk j), .echo nm j i th (e j)) ∈ σ.shown) :
    Tri c D (each (fun j => getBit (.check (pk j) (.echo nm j i th (e j)) 32 (tags j))) l)
      (loc c.cd c.nk c.cm σ (each (fun j => getBit (.check (pk j) (.echo nm j i th (e j)) 32 (tags j))) l)) x z fun bs y bs' z' =>
      bs' = bs ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv ∧ y.1.names = x.1.names ∧ ∀ u ∈ l.zip bs, u.2 = true →
        isVal (x.1.name (pk u.1)) = false → (look x.1.priv (x.1.name (pk u.1), .echo nm u.1 i th (e u.1))).isSome := by
  induction l generalizing x z D with
  | nil => exact Tri.ret ⟨rfl, .refl hs so, rfl, rfl, rfl, fun _ h => by cases h⟩
  | cons j l ih =>
    have one : ∀ D', Tri c D' (getBit (.check (pk j) (.echo nm j i th (e j)) 32 (tags j)))
        (loc c.cd c.nk c.cm σ (getBit (.check (pk j) (.echo nm j i th (e j)) 32 (tags j)))) x z
        fun a y b z' => b = a ∧ Both x z y z' ∧ z'.known = z.known :=
      fun D' => Tri.bind (T := .ask _ .ret) (k' := fun a => loc c.cd c.nk c.cm σ (match a with | .bit b => .ret b | _ => Prog.fail))
        (tri_check1 hs so h1 (h2 j List.mem_cons_self)) fun a y b v ⟨q, B⟩ => by
          subst q; cases b <;> first | exact Tri.fail | exact Tri.ret ⟨rfl, B⟩
    simp only [each, Prog.map]; rw [loc_bind]
    refine Tri.bind ((one _).post (post_check rfl)) fun t y t' v ⟨⟨e1, B, ek⟩, p1, p2, p3⟩ => ?_
    subst e1
    have nm' : ∀ a, y.1.name a = x.1.name a := fun a => by simp only [ISt.name, p2]
    rw [loc_bind]
    refine Tri.bind (ih B.same B.sound (fun k hk => twSome (fun _ => B.grow.val) (h1 k hk))
      fun a ha => by rw [nm', p1]; exact h2 a (List.mem_cons_of_mem _ ha))
      fun bs y' bs' v' ⟨e2, B', ek', q1, q2, q3⟩ => Tri.ret ⟨by rw [e2], B.trans B', ek'.trans ek, q1.trans p1, q2.trans p2, fun u hu ht hv => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · obtain ⟨w, _, hw⟩ := p3 ht
      rw [valAt_sec _ hv, p1] at hw; dsimp only; rw [hw]; rfl
    · have := q3 u hu ht (nm' _ ▸ hv); rwa [nm', p1] at this
theorem tri_checks {D} {pk : Id → Nat} {i : Id} {th : Y} {nm : Tn} {snd : List Id} {e : Id → Vec}
    {tags : Id → Bytes} (hs : Same x z) (so : Sound x) (h1 : ∀ k ∈ σ.shown, (valAt x.1 k.1 k.2).isSome)
    (h2 : ∀ j ∈ snd, j ≠ i → (look x.1.priv (x.1.name (pk j), .echo nm j i th (e j))).isSome →
      (x.1.name (pk j), .echo nm j i th (e j)) ∈ σ.shown) :
    Tri c D (checks pk i th nm snd e tags) (loc c.cd c.nk c.cm σ (checks pk i th nm snd e tags)) x z fun ok y ok' z' =>
      ok' = ok ∧ Both x z y z' ∧ z'.known = z.known ∧ y.1.priv = x.1.priv ∧ y.1.names = x.1.names ∧ (∀ j, ok j = true → j ∈ snd ∧ j ≠ i) ∧
      ∀ j, ok j = true → isVal (x.1.name (pk j)) = false → (look x.1.priv (x.1.name (pk j), .echo nm j i th (e j))).isSome := by
  have ml : ∀ j, j ∈ snd.filter (· ≠ i) → j ∈ snd ∧ j ≠ i := fun j hj => ⟨(List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2⟩
  unfold RO.checks Prog.map; dsimp only; rw [loc_bind]
  refine Tri.bind (tri_checkL _ hs so h1 fun j hj => h2 j (ml j hj).1 (ml j hj).2) fun bs y bs' v ⟨e1, B, ek, q1, q2, q3⟩ => ?_
  subst e1
  have key : ∀ j, ((((snd.filter (· ≠ i)).zip bs').find? fun u => u.1 = j).map (·.2)).getD false = true →
      (j, true) ∈ (snd.filter (· ≠ i)).zip bs' := fun j hj => by
    cases q : ((snd.filter (· ≠ i)).zip bs').find? fun u => u.1 = j with
    | none => rw [q] at hj; cases hj
    | some u =>
      rw [q] at hj
      have : u = (j, true) := Prod.ext (by simpa using List.find?_some q) hj
      exact this ▸ List.mem_of_find?_eq_some q
  exact Tri.ret ⟨rfl, B, ek, q1, q2, fun j hj => ml j (List.of_mem_zip (key j hj)).1, fun j hj => q3 _ (key j hj) rfl⟩

end E2E.TR
