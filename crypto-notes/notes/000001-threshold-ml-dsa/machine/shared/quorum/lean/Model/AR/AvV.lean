import Model.AR.Hot
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
attribute [local irreducible] unifT

def avStrip : RunOut → RunOut | .pass _ cs f => .pass Vec.nil.sec cs f | o => o
def avKeep (v : VSt) (n : Nat) (i : Id) : RunOut → VSt | .pass o .. => { v with out := upd2 v.out n i o } | _ => v
section
variable (E : Env) (cap : Caps) (d : Dist Om) (v : VSt) (τ : Table Bytes Y) (L : List LSt) {γ : Type}
noncomputable def avStep : Step LSt EngQ RunOut := (engC d).step
noncomputable def avLow : Step (Table Bytes Y × List LSt) LQ LA := (low (engC d) cap.run).step
theorem av_vst : vst E cap d = Prog.wrap (vault E) (avLow cap d) := rfl
theorem av_low (n : Nat) (q : EngQ) {s : LSt} (h : L[n]? = some s) (G : LA × Table Bytes Y × List LSt → Rat) :
    (avLow cap d (τ, L) (.inr (n, q))).E G = (avStep d s q).E fun r => G (.inr r.1, (τ, L.set n r.2)) := by
  have e : vecStep (avStep d) L (n, q) = (avStep d s q).map fun r => (r.1, L.set n r.2) := by
    unfold vecStep; simp only [h]
  have e2 : avLow cap d (τ, L) (.inr (n, q)) =
      (((vecStep (avStep d) L (n, q)).map fun r => ((.inr r.1 : LA), r.2)).map fun r => (r.1, (τ, r.2))) := rfl
  rw [e2, e]; simp only [E_map]
theorem av_call (n : Nat) (i : Id) (q : EngQ) {s : LSt} (h : L[n]? = some s) (G : (VA × VSt) × Table Bytes Y × List LSt → Rat) :
    ((callRun v n i q).run (avLow cap d) (τ, L)).E G =
      (avStep d s q).E fun r => G ((.out (avStrip r.1), avKeep v n i r.1), (τ, L.set n r.2)) := by
  simp only [callRun, Prog.run, E_bind]
  rw [av_low cap d τ L n q h]
  refine E_congr _ fun r => ?_
  obtain ⟨o, u⟩ := r
  cases o <;> simp [Prog.run, avStrip, avKeep]
theorem av_act (c : Om) {n : Nat} {R : Par} {ω : Om} {p : Pin} {t : RunSt} (h : L[n]? = some (some (R, ω, p, t))) (i : Id) (x : RunIn)
    (k : RunOut → Prog VQ VA γ) (q : VQ) (v' : VSt) (hq : vault E v q = callRun v' n i (.act x))
    (f : γ × VSt × Table Bytes Y × List LSt → Rat) :
    ((askOut q k).run (vst E cap (.pure c)) (v, τ, L)).E f =
      ((k (avStrip (R.step (p.merge ω c) t x).1)).run (vst E cap (.pure c)) (avKeep v' n i (R.step (p.merge ω c) t x).1, τ,
        L.set n (some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2)))).E f := by
  simp only [askOut, Prog.run, E_bind]
  rw [av_vst]
  simp only [Prog.wrap, E_map, hq]
  rw [av_call cap _ _ τ L _ _ _ h]
  have e : avStep (.pure c) (some (R, ω, p, t)) (.act x) = (Dist.pure c).map fun c =>
      ((R.step (p.merge ω c) t x).1, some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2)) := rfl
  rw [e, E_map, E_pure]; try rfl
end

section
variable {U : Setup} {cap : Caps} {E : Env} {W : World} {v : VSt} {τ : Table Bytes Y} {L : List LSt}
theorem av_ist {q : Cmd} {a : Ans} {w' : IW} {d : Dist Om}
    (H : ∀ f : (Ans × World) × VSt × Table Bytes Y × List LSt → Rat,
      ((ctrl (wide U cap) cap E false W q).run (vst E cap d) (v, τ, L)).E f = f ((a, w'.1), w'.2))
    (nb : ¬ AL.Barred (wide U cap) W q := by exact id) :
    Eqv (ist U cap E d (W, v, τ, L) q) (.pure (a, w')) := fun f => by
  simp only [ist, Prog.wrap, E_map, E_pure, AL.ctrl1, if_neg nb]; rw [H]
theorem av_code_div {d n : Nat} (h : n ≤ cap.run) : code cap d n / (cap.run + 1) = d := by
  unfold code
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
theorem av_com {d n : Nat} (h : n ≤ cap.run) : (wide U cap).com (code cap d n) = U.com d := by
  show U.com _ = _; rw [av_code_div h]
theorem av_code_inj {d d' n n' : Nat} (h : n ≤ cap.run) (h' : n' ≤ cap.run) (e : code cap d n = code cap d' n') : d = d' ∧ n = n' := by
  have a := av_code_div (d := d) h; rw [e, av_code_div h'] at a
  subst a; unfold code at e; omega
theorem av_par {names hd name n} (h : n ≤ cap.run) (h' : idxOf names name ≤ cap.run) :
    (wide U cap).par (hdI cap names hd name n) = U.par hd := by
  unfold Setup.par hdI; dsimp only
  rw [av_com h, av_com (by split <;> assumption)]; rfl
end
theorem av_upd_ne {α β : Type} [DecidableEq α] (g : α → β) {a a' : α} (b : β) (h : a' ≠ a) : upd g a b a' = g a' := if_neg h
theorem av_upd {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : upd g a b a = b := if_pos rfl
theorem av_upd2_self {β : Type} (g : Nat → Id → β) (n : Nat) (i : Id) (b : β) : upd2 g n i b n i = b := by simp [upd2, upd]
theorem av_upd2_ne {β : Type} (g : Nat → Id → β) {n a : Nat} {i j : Id} (b : β) (h : (a, j) ≠ (n, i)) : upd2 g n i b a j = g a j := by
  unfold upd2 upd; split
  · rename_i e; subst e; exact if_neg fun q => h (by rw [q])
  · rfl
theorem av_idx {α : Type} {l : List α} (nd : l.Nodup) {a b : Nat} {r : α} (h : l[a]? = some r) (h' : l[b]? = some r) : b = a := by
  obtain ⟨u, e⟩ := List.getElem?_eq_some_iff.1 h; obtain ⟨v, e'⟩ := List.getElem?_eq_some_iff.1 h'
  rw [← nd.idxOf_getElem a u, ← nd.idxOf_getElem b v, e, e']
theorem av_look_cons {X A : Type} [DecidableEq X] (k k' : X) (v : A) (τ : Table X A) :
    look ((k, v) :: τ) k' = if k = k' then some v else look τ k' := rfl
theorem av_set_self {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) : l = l.set k a := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 h; simp
theorem av_sum_erase {α : Type} [DecidableEq α] (f : α → Nat) : ∀ {t : List α} {a : α}, a ∈ t → (t.map f).sum = f a + ((t.erase a).map f).sum
  | b :: t, a, h => by
    by_cases e : b = a
    · subst e; simp
    · rw [List.erase_cons_tail (by simpa using e), List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        av_sum_erase f ((List.mem_cons.1 h).resolve_left fun q => e q.symm)]; omega
theorem av_sum_le {α : Type} [DecidableEq α] (f : α → Nat) : ∀ {l t : List α}, l.Nodup → (∀ a ∈ l, a ∈ t) → (l.map f).sum ≤ (t.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: l, t, nd, h => by
    rw [List.nodup_cons] at nd
    rw [av_sum_erase f (h a List.mem_cons_self), List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (av_sum_le f nd.2 fun b hb =>
      (List.mem_erase_of_ne fun (e : b = a) => nd.1 (e ▸ hb)).2 (h b (List.mem_cons_of_mem _ hb))) _

structure Agree (i : Id) (ω : Om) (p : Pin) (t : RunSt) (ω' : Om) (p' : Pin) (t' : RunSt) : Prop where
  s : ∀ y, p.s y = true → p'.s y = true ∧ ∀ n, ω'.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
    ω'.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n)
  s_new : ∀ y, p'.s y = true → p.s y = true ∨ Reads i (fun _ => .inl ()) y
  blk : ∀ j, p.b j = true → p'.b j = true ∧ ∀ u, ω'.2.2 (j, u) = ω.2.2 (j, u)
  b : ∀ j, j ≠ i → p'.b j = p.b j ∧ t'.join j = t.join j ∧ t'.tr j = t.tr j ∧ t'.dead j = t.dead j
  tags : ∀ g ∈ t.tags, g ∈ t'.tags
  join : t'.join i ≠ none
theorem Agree.trans {i ω p t ω' p' t' ω'' p'' t''} (A : Agree i ω p t ω' p' t') (B : Agree i ω' p' t' ω'' p'' t'') :
    Agree i ω p t ω'' p'' t'' :=
  ⟨fun y h => ⟨(B.s y (A.s y h).1).1, fun n => ⟨((B.s y (A.s y h).1).2 n).1.trans ((A.s y h).2 n).1,
      ((B.s y (A.s y h).1).2 n).2.trans ((A.s y h).2 n).2⟩⟩, fun y h => (B.s_new y h).elim (A.s_new y) .inr,
   fun j h => ⟨(B.blk j (A.blk j h).1).1, fun u => ((B.blk j (A.blk j h).1).2 u).trans ((A.blk j h).2 u)⟩,
   fun j e => ⟨(B.b j e).1.trans (A.b j e).1, (B.b j e).2.1.trans (A.b j e).2.1, (B.b j e).2.2.1.trans (A.b j e).2.2.1,
     (B.b j e).2.2.2.trans (A.b j e).2.2.2⟩, fun g h => B.tags g (A.tags g h), B.join⟩
theorem av_mix {F : Type} [Field F] (C : Id → Bool) (al : Id → Alt) (i : Id) (t t' : Ix → F) (kn : Lab → Id → Id → Nat → F)
    (h : ∀ y, Reads i (fun _ => .inl ()) y → ∀ n, t (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = t' (y.1, y.2.1, y.2.2.1, y.2.2.2, n)) :
    mix C (fun _ => true) al i t kn = mix C (fun _ => true) al i t' kn := by
  funext l a b n
  unfold mix; dsimp only
  by_cases e : a ≠ i ∧ b ≠ i
  · rw [if_pos e, if_pos e]
  · have : rdS t (.inl ()) l a b n = rdS t' (.inl ()) l a b n := by
      unfold rdS; split
      · exact h (.inl (), l, a, b) ⟨by by_cases a = i <;> simp_all, rfl⟩ _
      · rfl
    simp only [if_neg e, if_true, this]
theorem Agree.view_s {i ω p t ω' p' t'} (A : Agree i ω p t ω' p' t') (C : Id → Bool) {j : Id} {J : Join} (hl : J.link = fun _ => true)
    (h : ∀ y, Reads j (fun _ => .inl ()) y → p.s y = true) : (view C ω' j J).s = (view C ω j J).s := by
  unfold view; dsimp only; rw [hl]
  rw [av_mix C _ j ω'.1 ω.1 _ fun y r n => ((A.s y (h y r)).2 n).1, av_mix C _ j ω'.2.1 ω.2.1 _ fun y r n => ((A.s y (h y r)).2 n).2]
theorem av_view_blk (C : Id → Bool) {ω ω' : Om} {j : Id} (J : Join) (h : ∀ u, ω'.2.2 (j, u) = ω.2.2 (j, u)) :
    (view C ω' j J).blk = (view C ω j J).blk := by
  funext a n k; unfold view; dsimp only; split
  · rw [h]
  · rfl
theorem av_merge_agree {i : Id} {ω c' : Om} {p p' : Pin} {t t' : RunSt} (hs : ∀ y, p.s y = true → p'.s y = true)
    (hn : ∀ y, p'.s y = true → p.s y = true ∨ Reads i (fun _ => .inl ()) y) (hi : p.b i = true → p'.b i = true)
    (hb : ∀ j, j ≠ i → p'.b j = p.b j ∧ t'.join j = t.join j ∧ t'.tr j = t.tr j ∧ t'.dead j = t.dead j) (ht : ∀ g ∈ t.tags, g ∈ t'.tags)
    (hj : t'.join i ≠ none) : Agree i ω p t (p.merge ω c') p' t' :=
  ⟨fun y h => ⟨hs y h, fun n => by simp [Pin.merge, h]⟩, hn, fun j h => ⟨by
    by_cases e : j = i
    · subst e; exact hi h
    · rw [(hb j e).1]; exact h, fun u => by simp [Pin.merge, h]⟩, hb, ht, hj⟩
theorem Agree.has {i ω p t ω' p' t'} (A : Agree i ω p t ω' p' t') {e : Sl} {v}
    (h : match e with | .p k l a b => p.s (k, l, a, b) = true | .q k l a b => p.s (k, l, a, b) = true | .b j _ => p.b j = true)
    (H : Has e ω v) : Has e ω' v := by
  cases e with
  | p k l a b => exact fun n => ((A.s _ h).2 n).1.trans (H n)
  | q k l a b => exact fun n => ((A.s _ h).2 n).2.trans (H n)
  | b j a => exact fun n => ((A.blk _ h).2 _).trans (H n)
theorem av_keys_true {i : Id} {J : Join} (h : J.link = fun _ => true) : keysOf i J = fun _ => .inl () := by
  funext j; simp [keysOf, h]
theorem av_step_join {R : Par} {i : Id} (hi : i ∈ R.places) (hc : R.C i = false) (ω : Om) {t : RunSt} (hj : t.join i = none) (J : Join) :
    R.step ω t (.join i J) = (.msg (R.send (view R.C ω i J) J.key i []), { t with join := upd t.join i (some J), tr := upd t.tr i [] }) := by
  have : 0 < R.stop i := by unfold Par.stop Par.k; repeat' split
                            all_goals omega
  unfold Par.step; dsimp only
  rw [if_pos ⟨hi, hc, by rw [hj]; rfl⟩]
  unfold Par.emit; dsimp only
  rw [if_neg fun h => by have := h.1; simp at this; omega]
  have l0 : R.lst 0 = none := by
    have : 1 ≤ R.k := by unfold Par.k; split <;> omega
    unfold Par.lst Par.lstP
    repeat' split
    all_goals first | rfl | omega
  simp [Par.newTags, l0]
end E2E.AR
