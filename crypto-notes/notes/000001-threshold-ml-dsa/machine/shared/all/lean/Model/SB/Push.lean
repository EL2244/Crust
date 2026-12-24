import Model.SB.PushB
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K}

def Fresh (s : ISt K) (n : KN K) : Prop :=
  n ∈ s.names ∨ isVal n ∨ isTree n ∨
    (¬ isBase n ∧ Live s n ∧ ∀ th i w ids l, n = .vk th i w ids l → ∀ ids' l', ¬ Wait s (.vk th i w ids' l'))
theorem more_push (s : ISt K) (g : Gh K) (n : KN K) : More s g (s.push n) g n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
theorem Inv.push (H : Inv s g) {n : KN K} (hw : WF s g n) (hf : Fresh s n) : Inv (s.push n) g := by
  have M := more_push s g n
  refine M.inv H (fun _ h => h) (hw.mono (fun _ h => h) (fun _ h => h) fun _ _ h => h) (fun _ h => h)
    (fun e h => ⟨M.sub (H.made e h).1, (H.made e h).2⟩) H.uniq H.encs (fun h m e => ?_) (fun h a c e t => ?_) fun h th i w ids l e _ => ?_
  all_goals subst e
  · rcases hf with z | z | z | z
    · exact absurd z h
    · exact z.elim
    · exact z.elim
    · exact (z.1 trivial).elim
  · rcases hf with z | z | z | z
    · exact absurd z h
    · exact z.elim
    · exact (vtag_not_tree t z).elim
    · exact z.2.1.2.2 a c rfl t
  · rcases hf with z | z | z | z
    · exact absurd z h
    · exact z.elim
    · exact z.elim
    · exact z.2.2 _ _ _ _ _ rfl
theorem Calm.push (hc : Calm s) {n : KN K} (hf : Fresh s n) : Calm (s.push n) :=
  (more_push s { cd := ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ h => nomatch h⟩ } n).calm hc
    fun h th i w ids l e _ => by
      subst e
      rcases hf with z | z | z | z
      · exact absurd z h
      · exact z.elim
      · exact z.elim
      · exact z.2.1.2.1 _ _ _ _ _ rfl
theorem U_push (H : Inv s g) {n : KN K} (hw : WF s g n) (hf : Fresh s n)
    {F : RS K → Rat} (hF : Fn F) (x : RS K → KN K) (hx : ∀ G, Good s g G → ∀ r, Rel s g k G r → x r = rn s g G n) :
    U s g k (fun r => F (pushN r (x r))) ≤ U (s.push n) g k F + (s.names.length + s.ro.length) * w384 := by
  have H' := H.push hw hf
  have kp : Keep s g (s.push n) g := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := U_step (s := s) (g := g) (k := k) (s' := s.push n) (g' := g) (k' := k) (F := fun r => F (pushN r (x r))) hF
    (fun _ => hF.le _) rfl (fun G => (n ∉ s.names ∧ Live s n ∧ ¬ isBase n) ∧ Meets s g n G) fun G hg hb r hr => by
      have := step_push (G' := G) (r' := pushN r (x r)) (more_push s g n) H H' hg hr rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ h => h) (fun _ h => .inl h)
        (fun a b => by
          have z := ((hf.resolve_left a).resolve_left b.1).resolve_left b.2.1
          rw [kp.val]
          refine ⟨fun y hy t p q e => hb ⟨⟨a, z.2.1, z.1⟩, .inl ⟨y, hy, t, p, q, e⟩⟩, fun c _ => look_none fun u m => ?_⟩
          exact hb ⟨⟨a, z.2.1, z.1⟩, .inr ⟨_, m, c, rfl⟩⟩)
        rfl rfl (by rw [kp.rn, ← hx G hg r hr]; rfl) rfl (by rw [kp.rn]; exact hr.encs) hr.made hr.decd hr.kem
      exact ⟨this.1, _, this.2, Rat.le_refl⟩
  refine Rat.le_trans h1 (Rat.add_le_add_left.2 ?_)
  by_cases c : n ∉ s.names ∧ Live s n ∧ ¬ isBase n
  · exact Rat.le_trans (P_mono _ fun _ h => h.2) (cost_new H hw c.2.1 c.2.2 c.1)
  · rw [P_false _ fun _ h => c h.1]
    exact Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) w384_nn
def pushOpen (s : ISt K) (n : KN K) (v : Bytes) : ISt K := ISt.push { s with opened := (n, v) :: s.opened } n
theorem pushOpen_self (s : ISt K) (n : KN K) (v : Bytes) : look (pushOpen s n v).opened n = some v := look_self ..
theorem Inv.pushOpen (H : Inv s g) {n : KN K} {v : Bytes} (hv : isVk n) (hn : n ∉ s.names) (hw : WF s g n) (ho : Opened s v n) :
    Inv (pushOpen s n v) g := by
  have M : More s g (SB.pushOpen s n v) g n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨hv, hn, v, rfl, ho⟩⟩
  refine M.inv H (fun _ h => h) (hw.mono (fun _ h => h) (fun _ h => h) fun _ _ h => h) (fun _ h => h)
    (fun e h => ⟨M.sub (H.made e h).1, (H.made e h).2⟩) H.uniq H.encs (fun _ m e => ?_) (fun _ a c e _ => ?_) fun _ _ _ _ _ _ _ w => ?_
  · subst e; exact hv.elim
  · subst e; exact hv.elim
  · have := w.hid.2; rw [pushOpen_self] at this; cases this
theorem Calm.pushOpen (hc : Calm s) {n : KN K} (hv : isVk n) (v : Bytes) : Calm (pushOpen s n v) := fun th i w ids l hw => by
  have q : n ≠ .vk th i w ids l := fun e => by have := hw.hid.2; rw [← e, pushOpen_self] at this; cases this
  have _ := hv
  exact hc th i w ids l ⟨(List.mem_append.1 hw.1).resolve_right fun z => q (List.mem_singleton.1 z).symm, trivial,
    (look_ne q v s.opened).symm.trans hw.2.2⟩
theorem U_pushOpen (H : Inv s g) {n : KN K} {v : Bytes} (hv : isVk n) (hn : n ∉ s.names) (hw : WF s g n) (ho : Opened s v n)
    {F : RS K → Rat} (hF : Fn F) : U s g k (fun r => F (pushN r (.val v))) ≤ U (pushOpen s n v) g k F := by
  have H' := H.pushOpen hv hn hw ho
  have M : More s g (pushOpen s n v) g n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨hv, hn, v, rfl, ho⟩⟩
  refine U_le (fun _ => Vg_nonneg hF.nn) fun G hg r hr => ?_
  have A := M.agree (G := G) (G' := G) H (fun _ _ => rfl) fun _ _ => rfl
  have := step_push (G' := G) (r' := pushN r (.val v)) M H H' hg hr rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => h) (fun _ h => .inl h) (fun _ b => absurd ⟨hv, by rw [pushOpen_self]; exact Option.some_ne_none _⟩ b.2.2) rfl rfl
    (by rw [rn, if_neg (vk_not_tree hv), H'.val_bytes ((bytes_of_not_val (vk_not_val hv)).trans (pushOpen_self s n v))]; rfl) rfl
    (fun y => (hr.encs y).trans (A.encs H y).symm) hr.made hr.decd hr.kem
  exact Vg_ge hF this.1 this.2

def withEnc (s : ISt K) (y : (KN K × Tk) × Id × Id × (Party ⊕ K.EK)) (p : Party) (ct : K.CT) (n : KN K) : ISt K :=
  ISt.push { s with encs := (y, (ct, n)) :: s.encs, made := (p, ct, n) :: s.made } n
def Gh.addS (g : Gh K) (σ : Sl K) : Gh K := { g with sl := σ :: g.sl }
def named (s : ISt K) : List K.CT := s.ro.filterMap fun e => match e.1 with | .key _ c => ctOf c | _ => none
theorem named_len (s : ISt K) : (named s).length ≤ s.ro.length := List.length_filterMap_le _ _
theorem Inv.fresh (H : Inv s g) : KN.base s.names.length ∉ s.names := fun h => Nat.lt_irrefl _ (H.base _ h).1
theorem more_enc (s : ISt K) (g : Gh K) (y p ct n σ) : More s g (withEnc s y p ct n) (g.addS σ) n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
theorem Inv.enc (H : Inv s g) (y) (p : Party) (ct : K.CT) (hct : ct ∉ s.made.map (·.2.1)) :
    Inv (withEnc s y p ct (.base s.names.length)) (g.addS (.base s.names.length, none)) :=
  (more_enc s g y p ct _ _).inv H (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self (fun _ h => List.mem_cons_of_mem _ h)
    (fun e h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨List.mem_append_right _ List.mem_cons_self, trivial⟩
      · exact ⟨List.mem_append_left _ (H.made e h).1, (H.made e h).2⟩)
    (fun e h e' h' z => by
      rcases List.mem_cons.1 h with rfl | h <;> rcases List.mem_cons.1 h' with rfl | h'
      · rfl
      · exact absurd (List.mem_map.2 ⟨e', h', z.symm⟩) hct
      · exact absurd (List.mem_map.2 ⟨e, h, z⟩) hct
      · exact H.uniq e h e' h' z)
    (fun y' c e => by
      have e' : look ((y, (ct, KN.base s.names.length)) :: s.encs) y' = some c := e
      rw [look_cons] at e'; split at e'
      · exact .inr ⟨_, List.mem_cons_self, Option.some.inj e'⟩
      · exact (H.encs y' c e').imp id fun ⟨x, hx, z⟩ => ⟨x, List.mem_cons_of_mem _ hx, z⟩)
    (fun _ m e => by
      cases e
      exact ⟨by show _ < (s.names ++ [_]).length; simp, _, List.mem_cons_self, rfl⟩)
    (fun _ _ _ e => nomatch e) fun _ _ _ _ _ _ e => nomatch e
theorem Calm.enc (hc : Calm s) (y) (p : Party) (ct : K.CT) (m : Nat) : Calm (withEnc s y p ct (.base m)) :=
  (more_enc s { cd := ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ h => nomatch h⟩ } y p ct _
    (.base m, none)).calm hc fun _ _ _ _ _ _ e => nomatch e
noncomputable def aims (ct : K.CT) (l : Table (Call K) Big) : List Bytes :=
  l.filterMap fun e => match e.1 with | .key v c => if ctOf c = some ct then some v else none | _ => none
theorem aims_len (ct : K.CT) (l : Table (Call K) Big) : (aims ct l).length =
    ((l.filterMap fun e => match e.1 with | .key _ c => ctOf c | _ => none).filter (· = ct)).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨c, b⟩ := e
    unfold aims at ih ⊢
    cases c with
    | pub c => simpa only [List.filterMap_cons] using ih
    | key v c =>
      cases q : ctOf c with
      | none => simpa only [List.filterMap_cons, q, reduceCtorEq, if_false] using ih
      | some t =>
        by_cases z : t = ct
        · subst z; simp only [List.filterMap_cons, q, if_true, List.length_cons, ih, List.filter_cons, decide_true]
        · simp only [List.filterMap_cons, q, Option.some.injEq, z, if_false, ih, List.filter_cons, decide_false, Bool.false_eq_true]
theorem U_enc (H : Inv s g) {F : RS K → Rat} (hF : Fn F) (y) (p : Party) (ct : K.CT) (hct : ct ∉ s.made.map (·.2.1)) :
    U s g k (fun r => (unifT (Fin 32 → Fin 256)).E fun κ =>
        F (withEnc r.1 y p ct (.val (bytesOf κ)), { r.2 with made := (p, ct, κ) :: r.2.made })) ≤
      U (withEnc s y p ct (.base s.names.length)) (g.addS (.base s.names.length, none)) k F +
        ((named s).filter (· = ct)).length * w256 := by
  have H' := H.enc y p ct hct
  have M := more_enc s g y p ct (.base s.names.length) (.base s.names.length, none)
  have h1 := U_new (s := s) (g := g) (k := k) (s' := withEnc s y p ct (.base s.names.length))
    (g' := g.addS (.base s.names.length, none)) (.base s.names.length, none) rfl (k' := k)
    (F₀ := fun b r => F (withEnc r.1 y p ct (.val (b.take 32)), { r.2 with made := (p, ct, pre 32 (by decide) b) :: r.2.made }))
    (fun _ _ => hF.le _) hF (fun G => ∃ z ∈ aims ct s.ro, (G (.base s.names.length, none)).take 32 = z)
    (W := fun r => (unifT (Fin 32 → Fin 256)).E fun κ =>
      F (withEnc r.1 y p ct (.val (bytesOf κ)), { r.2 with made := (p, ct, κ) :: r.2.made }))
    (fun _ _ r _ => le_of_eq' (by rw [← E_pre 32 (by decide)]; exact E_congr _ fun b => by rw [bytesOf_pre]))
    fun G hg r hr G' e hb => by
      have b0 : ∀ x ∈ s.names, G' (x, none) = G (x, none) := fun x hx => e _ fun z => H.fresh ((Prod.mk.inj z).1 ▸ hx)
      have b1 : ∀ x c, G' (x, some c) = G (x, some c) := fun x c => e _ fun z => by cases congrArg Prod.snd z
      have A := M.agree H b1 b0
      have rb : rn (withEnc s y p ct (.base s.names.length)) (g.addS (.base s.names.length, none)) G' (.base s.names.length) =
          .val ((G' (.base s.names.length, none)).take 32) := if_neg id
      have := step_push (G' := G')
        (r' := (withEnc r.1 y p ct (.val ((G' (.base s.names.length, none)).take 32)),
          { r.2 with made := (p, ct, pre 32 (by decide) (G' (.base s.names.length, none))) :: r.2.made }))
        M H H' hg hr rfl rfl b0 b1 (fun _ h => List.mem_cons_of_mem _ h)
        (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | h
          · exact .inr H.fresh
          · exact .inl h)
        (fun _ _ => ⟨fun _ _ _ z => absurd rfl z, fun c ⟨x, hx, a, b⟩ => look_none fun u m => hb ⟨_, List.mem_filterMap.2 ⟨_, m, by
          rcases List.mem_cons.1 hx with rfl | h
          · exact if_pos b
          · exact absurd (a ▸ (H.made x h).1) H.fresh⟩, rfl⟩⟩) rfl rfl (by rw [rb]; rfl) rfl
        (fun y' => by
          show look ((y, _) :: r.1.encs) y' = (look ((y, _) :: s.encs) y').map _
          rw [look_cons, look_cons]; split
          · rw [Option.map_some, rb]
          · rw [hr.encs, A.encs H])
        (congrArg (ct :: ·) hr.made) hr.decd
        (by show ({ r.2 with made := _ :: r.2.made } : KS K) = { k with made := _ :: s.made.map _ }
            rw [hr.kem, A.mades H]; rfl)
      exact ⟨this.1, _, this.2, Rat.le_refl⟩
  refine Rat.le_trans h1 (Rat.add_le_add_left.2 ?_)
  rw [named, ← aims_len]
  refine P_exists _ _ _ fun z _ => ?_
  rw [← w32]
  exact slots_hit' List.mem_cons_self 32 (by decide) _ fun _ _ _ a b => a.trans b.symm
theorem Inv.encTo (H : Inv s g) (y) (ct : K.CT) (v : Bytes) : Inv { s with encs := (y, (ct, .val v)) :: s.encs } g :=
  { H with
    encs := fun y' c e => by
      have e' : look ((y, (ct, KN.val v)) :: s.encs) y' = some c := e
      rw [look_cons] at e'; split at e'
      · exact .inl (Option.some.inj e' ▸ trivial)
      · exact H.encs y' c e' }
theorem U_encTo {F : RS K → Rat} (hF : Fn F) (y) (ct : K.CT) (v : Bytes) :
    U s g k (fun r => F ({ r.1 with encs := (y, (ct, .val v)) :: r.1.encs }, r.2)) ≤
      U { s with encs := (y, (ct, .val v)) :: s.encs } g k F := by
  have kp : Keep s g { s with encs := (y, (ct, .val v)) :: s.encs } g := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine U_le (fun _ => Vg_nonneg hF.nn) fun G hg r hr => Vg_ge hF ?_ ?_
  · exact ⟨kp.val G ▸ hg.inj, kp.val G ▸ hg.ks, kp.cipher G ▸ hg.pend⟩
  · refine ⟨hr.τ, hr.pub, kp.val G ▸ kp.ent G ▸ hr.sec, kp.val G ▸ hr.out, kp.rn G ▸ hr.names, kp.ent G ▸ hr.priv,
      fun y' => ?_, hr.made, hr.decd, hr.kem⟩
    show look ((y, _) :: r.1.encs) y' = (look ((y, _) :: s.encs) y').map _
    rw [look_cons, look_cons, kp.rn]; split
    · exact congrArg (fun n => some (ct, n)) (if_neg id).symm
    · exact hr.encs y'

end E2E.SB
