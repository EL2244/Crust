import Model.PM.CaseA
/-! More valid signatures than phases give a solution. -/
namespace E2E.PM.Ca
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
open Lighter (CallS AnsS Vq)
open Lighter.Layer.Low (Has)
open Sig.Encode (sigC IsBytes w1Encode)
attribute [local irreducible] unifT Lighter.Level.enc Lighter.Layer.cand sigW1 best32 sisOf Sis.Ok Sol.Ok Env.sib
variable {α : Type} {O : Bytes → Y} {sb : Lighter.Ball} {M : Mat}

/-- H as the adversary sees it. -/
def seen (O : Bytes → Y) (s : SM) (x : Bytes) : Y := (look s.1.low.tbl x).getD (O x)
theorem run_up (ka D) (P : Prog Bytes Y α) (G : α → List Plant → Rat) (s : SM) :
    (under O ((upH P).via (srv srcH sb M true ka D) s)).E (fun r => G r.1 r.2.2) = (under (seen O s) P).E fun a => G a s.2 := by
  induction P generalizing s with
  | ret x => simp only [upH, via, under_ret]
  | coin d k ih => simp only [upH, via, under_coin, ih]
  | ask x k ih =>
    simp only [upH, via, srv, under_bind, under_ask]
    split
    · next v e => rw [under_ret, show seen O s x = v by unfold seen; rw [e]; rfl]; exact ih _ _
    · next e =>
      rw [under_map, show seen O s x = O x by unfold seen; rw [e]; rfl]
      refine (under_ask ..).trans ((under_ret ..).trans ((ih _ _).trans ?_))
      congr 2
      funext z
      simp only [seen, look]; split
      · next g => rw [← g, e]; rfl
      · rfl
def muV (V : Bytes → Y) (k : Key) (m : Bytes) : Y := V (bytesOf (V k.pk) ++ m)
theorem under_mu (V k m) (g : Y → Rat) : (under V (muProg k m)).E g = g (muV V k m) := by
  simp only [muProg, askH, Prog.bind, under_ask, under_ret, muV]
def Valid (V : Bytes → Y) (E : Env) (k : Key) (μ : Y) (σ : Bytes) : Prop :=
  ∃ w, sigW1 E k σ = some w ∧ sigC σ = (bytesOf (V (bytesOf μ ++ w1Encode w))).take 64
theorem all_valid (V E k m) : ∀ l, All V (fun b => b = true → ∀ σ ∈ l, Valid V E k (muV V k m) σ) (allV E k m l)
  | [] => fun _ => nofun
  | σ :: l => by
    refine All.bind (P := fun b => b = true → Valid V E k (muV V k m) σ) ?_ fun b h => (all_valid V E k m l).map fun c g e x z => ?_
    · unfold verifyProg; split
      · exact nofun
      · next w e => exact fun d => ⟨w, e, of_decide_eq_true d⟩
    · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
      exact (List.mem_cons.1 z).elim (fun q => q ▸ h e1) (g e2 x)
theorem has_mem {τ} {f : Nat → Bytes} {ν} : ∀ {r : List Nat} {ys}, Has τ (r.map f) ys → ν ∈ r → ∃ y ∈ ys, look τ (f ν) = some y
  | _ :: _, [], h, _ => h.elim
  | _ :: _, y :: _, h, m => (List.mem_cons.1 m).elim (fun e => ⟨y, List.mem_cons_self, e ▸ h.1⟩) fun m =>
    let ⟨z, a, b⟩ := has_mem h.2 m; ⟨z, List.mem_cons_of_mem _ a, b⟩
theorem has_ne {τ} {f : Nat → Bytes} {c : Y → α} {ν ν'} (ne : ν ≠ ν') : ∀ {r : List Nat} {ys}, Has τ (r.map f) ys → (ys.map c).Nodup → ν ∈ r → ν' ∈ r →
    ∃ y y', look τ (f ν) = some y ∧ look τ (f ν') = some y' ∧ c y ≠ c y'
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, y :: _, h, n, m, m' => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 m with e | q <;> rcases List.mem_cons.1 m' with e' | q'
    · exact absurd (e.trans e'.symm) ne
    · obtain ⟨z, a, b⟩ := has_mem h.2 q'
      exact ⟨y, z, e ▸ h.1, b, fun g => n1 (g ▸ List.mem_map_of_mem a)⟩
    · obtain ⟨z, a, b⟩ := has_mem h.2 q
      exact ⟨z, y, b, e' ▸ h.1, fun g => n1 (g ▸ List.mem_map_of_mem a)⟩
    · exact has_ne ne h.2 n2 q q'
theorem pts_eq (p : Plant) : pts M p = (KL.rank M (p.at M)).map fun ν => bytesOf p.μ ++ KL.enc (KL.cand M (p.at M) ν) := rfl
theorem look_in {X Z : Type} [DecidableEq X] {x : X} : ∀ τ : Table X Z, (∀ y, look τ x = some y → (x, y) ∈ τ) ∧ (look τ x = none → ∀ y, (x, y) ∉ τ)
  | [] => ⟨nofun, fun _ _ => nofun⟩
  | (a, b) :: τ => by
    simp only [look]
    split
    · next e => exact ⟨fun y g => by cases g; rw [e]; exact List.mem_cons_self, nofun⟩
    · next e => exact ⟨fun y g => List.mem_cons_of_mem _ ((look_in τ).1 y g), fun g y m =>
        (List.mem_cons.1 m).elim (fun q => e (Prod.mk.inj q).1.symm) ((look_in τ).2 g y)⟩
theorem tag_none {pl x} (h : look (tags M pl) x = none) : ∀ p ∈ pl, x ∉ pts M p := fun p m z => by
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 m
  rw [pts_eq] at z
  obtain ⟨ν, b, c⟩ := List.mem_map.1 z
  exact (look_in _).2 h (i, ν) (List.mem_flatMap.2 ⟨(p, i), List.mem_zipIdx_iff_getElem?.2 e, List.mem_map.2 ⟨ν, b, by rw [← c]⟩⟩)
theorem tag_some {pl x t} (h : look (tags M pl) x = some t) :
    ∃ p, pl[t.1]? = some p ∧ t.2 ∈ KL.rank M (p.at M) ∧ bytesOf p.μ ++ KL.enc (KL.cand M (p.at M) t.2) = x := by
  obtain ⟨p, m, a⟩ := List.mem_flatMap.1 ((look_in _).1 t h)
  obtain ⟨ν, b, c⟩ := List.mem_map.1 a
  obtain ⟨c1, rfl⟩ := Prod.mk.inj c
  exact ⟨p.1, List.mem_zipIdx_iff_getElem?.1 m, b, c1⟩
theorem meet_none : ∀ {l : List (Nat × α)} {old}, meet old l = none → (l.map (·.1)).Nodup ∧ ∀ x ∈ l, ∀ y, (x.1, y) ∉ old
  | [], _, _ => ⟨.nil, nofun⟩
  | x :: l, old, h => by
    unfold meet at h
    split at h
    · cases h
    · next e =>
      obtain ⟨a, b⟩ := meet_none h
      refine ⟨List.nodup_cons.2 ⟨fun m => ?_, a⟩, fun z m y g => (List.mem_cons.1 m).elim (fun q => (look_in _).2 e y (q ▸ g))
        fun m => b z m y (List.mem_cons_of_mem _ g)⟩
      obtain ⟨z, m, q⟩ := List.mem_map.1 m
      exact b z m x.2 (by rw [q]; exact List.mem_cons_self)
theorem meet_some {R : α → α → Prop} {P : Nat × α → Prop} {r : α × α} : ∀ {l : List (Nat × α)} {old}, meet old l = some r →
    l.Pairwise (R ·.2 ·.2) → (∀ x ∈ old, P x ∧ ∀ y ∈ l, R x.2 y.2) → (∀ x ∈ l, P x) → R r.1 r.2 ∧ ∃ u, P (u, r.1) ∧ P (u, r.2)
  | x :: l, old, h, a, b, c => by
    unfold meet at h
    split at h
    · next y e =>
      cases h
      have := b _ ((look_in _).1 y e)
      exact ⟨this.2 x List.mem_cons_self, x.1, this.1, c x List.mem_cons_self⟩
    · obtain ⟨a1, a2⟩ := List.pairwise_cons.1 a
      exact meet_some h a2 (fun z m => (List.mem_cons.1 m).elim (fun q => q ▸ ⟨c x List.mem_cons_self, a1⟩)
        fun m => ⟨(b z m).1, fun y g => (b z m).2 y (List.mem_cons_of_mem _ g)⟩) fun z m => c z (List.mem_cons_of_mem _ m)
theorem split_pt {μ μ' : Y} {a b : Bytes} (h : bytesOf μ ++ a = bytesOf μ' ++ b) : μ = μ' ∧ a = b :=
  let x := List.append_inj h (by rw [PF.bytesOf_length, PF.bytesOf_length]); ⟨PF.bytesOf_inj x.1, x.2⟩
theorem few {l : List Bytes} {pl : List Plant} {μ : Y} (f : Bytes → Nat) (nd : (l.map f).Nodup)
    (h : ∀ a ∈ l, ∃ p, pl[f a]? = some p ∧ p.μ = μ) : l.length ≤ (pl.map (·.μ)).count μ := by
  have a := nd.length_le_of_subset (l₂ := (pl.zipIdx.filter fun x => x.1.μ == μ).map (·.2)) fun n m => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨p, b, c⟩ := h x m'
    exact List.mem_map.2 ⟨(p, f x), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 b, beq_iff_eq.2 c⟩, rfl⟩
  rw [List.length_map, List.length_map, ← List.countP_eq_length_filter] at a
  rw [List.count, List.countP_map, ← List.zipIdx_map_fst 0 pl, List.countP_map]
  exact a
theorem pick_ok (alg : StAlg) {E : Env} {k : Key} {s : SM} {u : List Y} (h : Inv O E.sib (cutA (E.xa k.ρ)) s u) {μ : Y} {l : List Bytes}
    (by' : ∀ σ ∈ l, IsBytes σ) (nd : l.Nodup) (lt : u.count μ < l.length) (v : ∀ σ ∈ l, Valid (seen O s) E k μ σ) :
    (under O (checkM E.sb (E.xa k.ρ) k.t (pickM E k μ l s.2))).E ind = 1 := by
  unfold pickM
  dsimp only
  split
  · next x e =>
    obtain ⟨σ, m, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    have n := List.find?_some e
    have n := tag_none (of_decide_eq_true n)
    obtain ⟨w, a, b⟩ := v σ m
    dsimp only
    rw [a, Option.getD_some] at n ⊢
    have c : seen O s (bytesOf μ ++ w1Encode w) = O (bytesOf μ ++ w1Encode w) := by
      unfold seen
      cases g : look s.1.low.tbl (bytesOf μ ++ w1Encode w) with
      | none => rfl
      | some y => exact (h.tbl _ _ g).elim id fun ⟨p, m, z⟩ => absurd z (n p m)
    have ok := PK.solOf_ok E k σ a μ
    rw [b, c, show E.sib = Env.sib ⟨fun _ => E.xa k.ρ, E.sb⟩ by unfold Env.sib; rfl] at ok
    simp only [checkM, solCheck, under_map, askH, under_ask, under_ret]
    exact (congrArg ind (decide_eq_true ok)).trans ind_true
  · next e =>
    generalize hT : (fun σ => look (tags (cutA (E.xa k.ρ)) s.2) (bytesOf μ ++ w1Encode ((sigW1 E k σ).getD fun _ _ => 0))) = tg
    have hT' : ∀ σ, look (tags (cutA (E.xa k.ρ)) s.2) (bytesOf μ ++ w1Encode ((sigW1 E k σ).getD fun _ _ => 0)) = tg σ := congrFun hT
    simp only [hT'] at e ⊢
    have key : ∀ σ ∈ l, ∃ w t p, sigW1 E k σ = some w ∧ sigC σ = (bytesOf (seen O s (bytesOf μ ++ w1Encode w))).take 64 ∧ tg σ = some t ∧
        s.2[t.1]? = some p ∧ t.2 ∈ KL.rank (cutA (E.xa k.ρ)) (p.at (cutA (E.xa k.ρ))) ∧ p.μ = μ ∧
        w1Encode w = KL.enc (KL.cand (cutA (E.xa k.ρ)) (p.at (cutA (E.xa k.ρ))) t.2) := fun σ m => by
      obtain ⟨w, a, b⟩ := v σ m
      cases g : tg σ with
      | none => exact absurd (decide_eq_true g) (List.find?_eq_none.1 e (σ, tg σ) (List.mem_map.2 ⟨σ, m, rfl⟩))
      | some t =>
        obtain ⟨p, c, d, f⟩ := tag_some ((hT' σ).trans g)
        rw [a, Option.getD_some] at f
        exact ⟨w, t, p, a, b, rfl, c, d, (split_pt f).1, (split_pt f).2.symm⟩
    simp only [checkM, under_ret]
    refine (congrArg ind (decide_eq_true ?_)).trans ind_true
    rw [List.map_map]
    generalize g : meet _ _ = o
    cases o with
    | none =>
      have y := (meet_none g).1
      rw [List.map_map] at y
      refine absurd (Nat.le_trans (few (fun σ => ((tg σ).getD (0, 0)).1) y fun a ha => ?_) (h.sub.count_le μ)) (Nat.not_le.2 lt)
      obtain ⟨_, t, p, -, -, x, y, -, z, -⟩ := key a ha
      exact ⟨p, by rw [x]; exact y, z⟩
    | some r =>
      obtain ⟨⟨σ, ν⟩, σ', ν'⟩ := r
      obtain ⟨ne, j, ⟨m1, c1⟩, m', c2⟩ := meet_some (R := fun a b : Bytes × Nat => a.1 ≠ b.1) (P := fun x => x.2.1 ∈ l ∧ (tg x.2.1).getD (0, 0) = (x.1, x.2.2)) g
        (List.pairwise_map.2 nd) nofun fun x m => by obtain ⟨a, q, rfl⟩ := List.mem_map.1 m; exact ⟨q, rfl⟩
      obtain ⟨w, t, p, a1, a2, a3, a4, a5, a6, a7⟩ := key σ m1
      obtain ⟨w', t', p', b1, b2, b3, b4, b5, -, b7⟩ := key σ' m'
      dsimp only at c1 c2 ne
      rw [a3, Option.getD_some] at c1
      rw [b3, Option.getD_some] at c2
      have c : t.1 = t'.1 := by rw [c1, c2]
      rw [show ν = t.2 by rw [c1], show ν' = t'.2 by rw [c2]]
      rw [← c, a4] at b4
      cases b4
      refine (alg E k σ σ' w w' (by' σ m1) (by' σ' m') ne a1 b1).1 _ t.2 t'.2 ((LF.KL_fit.2 _ _).2 _ a5) ((LF.KL_fit.2 _ _).2 _ b5) a7 b7 ?_
      split
      · next q => rw [a2, b2, a7, b7, q]
      · next q =>
        obtain ⟨h1, h2⟩ := h.has p (List.mem_of_getElem? a4)
        rw [pts_eq] at h1
        obtain ⟨y, y', c1, c2, c3⟩ := has_ne q h1 (Classical.not_not.1 h2) a5 b5
        rw [a2, b2, a7, b7, ← a6]
        unfold seen
        rw [c1, c2]
        exact c3
theorem cut_bytes {σ : Bytes} (h : IsBytes σ) : ∀ x ∈ cutS σ, IsBytes x := fun x m b z => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  exact h b (List.mem_of_mem_drop (List.mem_of_mem_take z))
theorem move_eq (A : Mat) (t : List Fq) (e : Nat → Fq) : addL t (shiftOf A e) = moveT A t e :=
  LF.tab_ext fun i hi => by unfold shiftOf; rw [LF.tab_getD _ _ hi]
attribute [local irreducible] moveT shiftOf addL pickM cutS
theorem end_le (alg : StAlg) (H E ρ sd m t l) (o : Out) {s : SM} {u : List Y} (h : Inv O E.sib (cutA (E.xa ρ)) s u) :
    (under O ((upH (judge l E ρ t o u)).via (srvT H E ρ sd m srcH true t) s)).E (fun r => ind r.1) ≤
      (under O ((endM H E ρ sd m t o.2 o.1 s).bind (checkM E.sb (E.xa ρ) (addL t ((o.2.map (shiftOf (E.xa ρ))).getD []))))).E ind := by
  have z : ∀ P : Prog Bytes Y Bool, 0 ≤ (under O P).E ind := fun _ => E_nonneg _ ind_nonneg
  refine Rat.le_trans (le_of_eq' (run_up _ _ _ (fun a _ => ind a) s)) ?_
  obtain ⟨o, _ | e⟩ := o
  · simp only [judge, under_ret, ind_false]; exact z _
  simp only [judge, endM, under_bind, under_map, under_mu, Option.map_some, Option.getD_some, move_eq]
  refine Rat.le_trans ?_ (le_of_eq' ((run_up _ _ _ (fun μ pl => (under O (checkM E.sb (E.xa ρ) (moveT (E.xa ρ) t e)
    (pickM E ⟨ρ, moveT (E.xa ρ) t e⟩ μ (cutS o.2) pl))).E ind) s).trans (under_mu ..)).symm)
  split
  · next lt =>
    simp only [many]
    split
    · next sh =>
      refine Rat.le_trans ((all_valid _ E _ o.1 (cutS o.2)).le fun b v => ?_) (E_le_const _ (z _) fun _ _ => Rat.le_refl)
      cases b
      · rw [ind_false]; exact z _
      · rw [ind_true]
        exact le_of_eq' (pick_ok (k := ⟨ρ, moveT (E.xa ρ) t e⟩) alg h (cut_bytes sh.1) sh.2.1 lt (v rfl)).symm
    · rw [under_ret, ind_false]; exact z _
  · rw [under_ret, ind_false]; exact z _
theorem walk (hA : KL.Apart M) (ka H t) (T : FS α) {β : Type} (f : α × List Y → FS β) (F : β × SM → Rat) (G : α × SM → Rat)
    (e : ∀ a u s, Inv O sb M s u → (under O ((f (a, u)).via (srv srcH sb M true ka (KL.simLaws sb M H t)) s)).E F ≤ G (a, s)) :
    ∀ u s, Inv O sb M s u → (under O (((T.via noteS u).bind f).via (srv srcH sb M true ka (KL.simLaws sb M H t)) s)).E F ≤
      (under O (T.via (srv srcH sb M true ka (KL.simLaws sb M H t)) s)).E G := by
  induction T with
  | ret x => intro u s h; simp only [via, Prog.bind, under_ret]; exact e _ _ _ h
  | coin d k ih => intro u s h; simp only [via, Prog.bind, under_coin]; exact E_mono _ fun b => ih b u s h
  | ask q k ih =>
    intro u s h
    simp only [via, noteS, Prog.bind, under_bind]
    exact (step_all hA ka H t h q).le fun r g => ih r.1 _ _ g
theorem via_fst (impl : SM → CallS → Prog Bytes Y (AnsS × SM)) (P : FS Bool) (u : List Y) (s : SM) :
    (under O ((P.map (·, u)).via impl s)).E (fun r => ind r.1.1) = (under O (P.via impl s)).E fun r => ind r.1 := by
  rw [under_via, under_via, E_run_map]
end Ca
open Skel Skel.U Skel.Prog PF2 in
attribute [local irreducible] srv judge endM checkM under upH in
theorem stCase : StCase := fun alg H E ρ sd m t l hA T => by
  refine lazy_le_of_under univY_ne _ _ [] (fun r : (Bool × List Y) × SM => ind r.1.1) ind fun O _ => ?_
  rw [under_bind]
  refine Ca.walk hA _ _ _ T (fun r => (upH (judge l E ρ t r.1 r.2)).map (·, r.2)) _ _ (fun a u s h => ?_) [] sM0 ⟨nofun, nofun, nofun, nofun, .slnil⟩
  exact Rat.le_trans (le_of_eq' (Ca.via_fst ..)) (Ca.end_le alg H E ρ sd m t l a h)

end E2E.PM
