import Signer.RedDef
import Quant.Count.Laws
/-! Laws for families that read the table of SampleInBall: wrappers with an invariant, tables in superposition, loops. -/
namespace MlDsa.Signer.Use
open Skel Skel.Q Skel.Dist Classical Spec Quant Quant.Cnt
open Problems (Y Env Rho Mat Sb bytesOf)
open Cover (Rets)
variable {G : Reg XQ Y} {Q A Q' A' α β τ : Type} {k m n : Nat}

theorem retsK_of {ok} {p : α → Prop} {P : Prog Q A α} (h : Rets p P) : RetsK ok p P := by
  induction P with
  | ret x => exact h
  | ask q f ih => exact fun a _ => ih a (h a)
  | coin d f ih => exact fun b hb => ih b (h b hb)
def key (b : Bytes) : Key := fun i => Fin.ofNat 256 (b.getD i 0)
variable (xa : Rho → Mat)
theorem sib_eq {sb sb' : Sb} {b : Bytes} (h : sb (key b) = sb' (key b)) : Env.sib ⟨xa, sb⟩ b = Env.sib ⟨xa, sb'⟩ b := by
  unfold Env.sib
  exact congrArg (fun s => Sig.sampleInBall (fun t => ((bytesOf s).getD (t / 8) 0).testBit (t % 8)) ((bytesOf s).drop 8)) h
/-- The two names of the entry for the value y of H. -/
def keys (y : Y) : List Key := [key ((bytesOf y).take 32), fun i => y ⟨i.val, by omega⟩]
theorem chal_eq {sb sb' : Sb} {y : Y} (h : ∀ c ∈ keys y, sb c = sb' c) : Env.chal ⟨xa, sb⟩ y = Env.chal ⟨xa, sb'⟩ y :=
  sib_eq xa (h _ List.mem_cons_self)
theorem full_eq {sb sb' : Sb} {y : Y} (h : ∀ c ∈ keys y, sb c = sb' c) : full ⟨xa, sb⟩ y = full ⟨xa, sb'⟩ y := by
  have e : sb (fun i => y ⟨i.val, by omega⟩) = sb' (fun i => y ⟨i.val, by omega⟩) := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  unfold full
  dsimp only
  rw [e]
theorem known_eq (pad : Orc.Pad) (sb : Sb) (p : XQ) : Orc.known ⟨xa, sb⟩ pad p = Orc.known ⟨xa, fun _ => sb (key p.2.1)⟩ pad p := by
  obtain ⟨d, x, i⟩ := p
  cases d <;> rfl
theorem known_vp (pad : Orc.Pad) (p : XQ) (F : Option Y → Prog Q A α) : VP any 1 fun sb => F (Orc.known ⟨xa, sb⟩ pad p) :=
  .loc [key p.2.1] (fun sb sb' e => by rw [known_eq xa pad sb, known_eq xa pad sb', e _ List.mem_cons_self]) (Nat.le_refl _)
theorem simView_eq (M : Mat) {c c' : Y → Sig.NP Int} (t r) {y : Y} (h : c y = c' y) : simView M c t r y = simView M c' t r y := by
  unfold simView; rw [h]
/-- A result that depends on the entries named by each item of a list. -/
theorem list_vp (l : List β) (ks : β → List Key) (hk : ∀ b, (ks b).length ≤ 2) (hl : l.length ≤ m) {γ : Type} (f : Sb → β → γ)
    (h : ∀ b (sb sb' : Sb), (∀ c ∈ ks b, sb c = sb' c) → f sb b = f sb' b) (g : List γ → α) :
    VP (Q := Q) (A := A) any (2 * m) fun sb => .ret (g (l.map (f sb))) := by
  refine .loc (l.flatMap ks) (fun sb sb' e => ?_) ?_
  · rw [List.map_congr_left fun b hb => h b sb sb' fun c hc => e c (List.mem_flatMap.2 ⟨b, hb, hc⟩)]
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 hl)
    clear hl
    induction l with
    | nil => exact Nat.le_refl _
    | cons b l ih => have := hk b; rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem upTo_len (stops : α → Bool) (f : Nat → Prog Q A α) (n κ : Nat) : Rets (fun l => l.length ≤ n) (upTo stops f n κ) := by
  induction n generalizing κ with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    refine Cover.rets_bind _ fun p => ?_
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact (ih _).map fun l hl => Nat.succ_le_succ hl
theorem upTo_vp (stops : Sb → α → Bool) (ks : α → List Key) (hk : ∀ b, (ks b).length ≤ 2)
    (h : ∀ b (sb sb' : Sb), (∀ c ∈ ks b, sb c = sb' c) → stops sb b = stops sb' b) (f : Nat → Prog Q A α) (n κ : Nat) :
    VP any (2 * n) fun sb => upTo (stops sb) f n κ := by
  induction n generalizing κ with
  | zero => exact .ret _
  | succ n ih =>
    refine VP.after (f κ) fun p => ?_
    have e : (fun sb => if stops sb p = true then Prog.ret [p] else (upTo (stops sb) f n (κ + 4)).map (p :: ·)) = fun sb =>
        (Prog.ret (stops sb p) : Prog Q A Bool).bind fun b => if b = true then Prog.ret [p] else (upTo (stops sb) f n (κ + 4)).map (p :: ·) := rfl
    rw [e]
    refine .more (VP.bind (m := 2) (n := 2 * n) (.loc (ks p) (fun sb sb' z => by rw [h p sb sb' z]) (hk p)) fun b => ?_) (by omega)
    cases b
    · exact (ih _).map _
    · exact .ret _
/-- A loop, or its stored result, and then a value computed from the items. -/
theorem loop_vp (o : Option (List α)) (ho : ∀ l, o = some l → l.length ≤ 1024) (stops : Sb → α → Bool) (ks : α → List Key)
    (hk : ∀ b, (ks b).length ≤ 2) {γ : Type} (p : Sb → α → γ) (h : ∀ b (sb sb' : Sb), (∀ c ∈ ks b, sb c = sb' c) → p sb b = p sb' b)
    (hs : ∀ b (sb sb' : Sb), (∀ c ∈ ks b, sb c = sb' c) → stops sb b = stops sb' b) (f : Nat → Prog Q A α) (g : List α → List γ → β) :
    VP any 4096 fun sb => (o.elim (upTo (stops sb) f 1024 0) .ret).map fun l => g l (l.map (p sb)) := by
  cases o with
  | some l => exact .more (list_vp l ks hk (ho l rfl) p h (g l)) (by decide)
  | none =>
    exact VP.bindK (m := 2 * 1024) (n := 2 * 1024) (upTo_vp stops ks hk hs f 1024 0) (fun _ => retsK_of (upTo_len ..))
      fun l hl => list_vp l ks hk hl p h (g l)
theorem loop_len (o : Option (List α)) (ho : ∀ l, o = some l → l.length ≤ 1024) (stops : α → Bool) (f : Nat → Prog Q A α) :
    Rets (fun l => l.length ≤ 1024) (o.elim (upTo stops f 1024 0) .ret) := by
  cases o with
  | some l => exact ho l rfl
  | none => exact upTo_len ..
theorem lookup_mem {κ ν : Type} [BEq κ] {l : List (κ × ν)} {a : κ} {v : ν} (h : l.lookup a = some v) : ∃ e ∈ l, e.2 = v := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨b, w⟩ := e
    rw [List.lookup_cons] at h
    split at h
    · exact ⟨_, List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨e, m, z⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ m, z⟩

theorem vp_via {T : Sb → Prog Q A α} (h : VP any n T) {c : Q → Nat} (hb : ∀ sb, Prog.Budget c (T sb) m) {I : τ → Prop}
    {f : Sb → τ → Q → Prog Q' A' (A × τ)} (hf : ∀ t q, I t → VP any (c q) (f · t q))
    (hI : ∀ sb t q, I t → Rets (fun r => I r.2) (f sb t q)) {fin : Sb → α × τ → Prog Q' A' β} (hfin : ∀ r, VP any k (fin · r))
    {t : τ} (ht : I t) : VP any (n + m + k) fun sb => ((T sb).via (f sb) t).bind (fin sb) := by
  induction h generalizing m t f fin with
  | ret x => exact .more (hfin (x, t)) (by omega)
  | @ask n q g _ ih =>
    have cq : c q ≤ m := (hb sb0).1
    have e : ∀ sb, ((Prog.ask q (g sb)).via (f sb) t).bind (fin sb) =
        (f sb t q).bind fun r => ((g sb r.1).via (f sb) r.2).bind (fin sb) := fun sb => Orc.bind_bind ..
    simp only [e]
    exact .more (VP.bindK (hf t q ht) (fun sb => retsK_of (hI sb t q ht)) fun r hr =>
      ih r.1 trivial (fun sb => (hb sb).2 r.1) hf hI hfin hr) (by omega)
  | coin d _ ih => exact .coin d fun b x => ih b x (fun sb => hb sb b x) hf hI hfin ht
  | more _ h ih => exact .more (ih hb hf hI hfin ht) (by omega)
  | read c' _ ih =>
    exact .more (.read c' fun s => ih s (fun _ => hb _) (f := fun sb => f (setAt sb c' s)) (fun t q z => (hf t q z).set c' s)
      (fun _ => hI _) (fun r => (hfin r).set c' s) ht) (by omega)
theorem land_via (pad : Orc.Pad) {T : QP G Q A α} {c : Q → Nat} (hb : T.Budget c 1 m) {I : τ → Prop}
    {f : Sb → τ → Q → Prog Q' A' (A × τ)} (hf : ∀ t q, I t → VP any (c q) (f · t q))
    (hI : ∀ sb t q, I t → Rets (fun r => I r.2) (f sb t q)) {fin : Sb → α × τ → Prog Q' A' β} (hfin : ∀ r, VP any k (fin · r))
    {t : τ} (ht : I t) : W any False (m + k) fun sb =>
      ((land ⟨xa, sb⟩ pad T).via (f sb) (fun _ => []) t).bind fun r => .ofProg (fin sb r) := by
  induction T generalizing m t with
  | ret x => exact .more (W.ofProg (hfin (x, t))) (by omega)
  | ask q g ih =>
    have e : ∀ sb, ((land ⟨xa, sb⟩ pad (.ask q g)).via (f sb) (fun _ => []) t).bind (fun r => .ofProg (fin sb r)) =
        (QP.ofProg (f sb t q)).bind fun r => ((land ⟨xa, sb⟩ pad (g r.1)).via (f sb) (fun _ => []) r.2).bind
          fun r => .ofProg (fin sb r) := fun sb => QP.bind_assoc ..
    simp only [e]
    exact .more (W.bindP (hf t q ht) (fun sb => retsK_of (hI sb t q ht)) fun r hr => ih r.1 (hb.2 r.1) hr) (by have := hb.1; omega)
  | coin d g ih => exact .coin d fun b x => ih b (hb b x) ht
  | meas J g ih => exact .meas _ fun o => ih o (hb o) ht
  | qry u g ih =>
    have e : ∀ sb : Sb, ((land ⟨xa, sb⟩ pad (.qry u g)).via (f sb) (fun _ => []) t).bind (fun r => .ofProg (fin sb r)) =
        .meas (perm (R := reg G) fun b => (Orc.known ⟨xa, fun _ => sb (key (G.pt b).2.1)⟩ pad (G.pt b)).elim b (G.act · b)) fun _ =>
          .qry [] (((land ⟨xa, sb⟩ pad g).via (f sb) (fun _ => []) t).bind fun r => .ofProg (fin sb r)) := fun sb => by
      simp only [← known_eq]; rfl
    simp only [e]
    have inv : ∀ (f : XQ → Option Y) (b : G.B), G.pt ((f (G.pt b)).elim b (G.act · b)) = G.pt b ∧
        (f (G.pt ((f (G.pt b)).elim b (G.act · b)))).elim ((f (G.pt b)).elim b (G.act · b))
          (G.act · ((f (G.pt b)).elim b (G.act · b))) = b := fun f b => by
      cases z : f (G.pt b) with
      | none => simp only [Option.elim, z, and_self]
      | some y => simp only [Option.elim, G.pt_act, z, G.act_act, and_self]
    exact .more (.call (R := reg G) (fun b => key (G.pt b).2.1)
      (fun s b => (Orc.known ⟨xa, fun _ => s⟩ pad (G.pt b)).elim b (G.act · b))
      (fun s b => ⟨congrArg (fun p : XQ => key p.2.1) (inv _ b).1, (inv _ b).2⟩) (.qry [] (ih hb.2 ht))) (by have := hb.1; omega)

/-- The draws of setUp, without the table. -/
noncomputable def draws : Dist ((Rho → Mat) × Orc.Pad × Rho) :=
  Problems.xaLaw.bind fun xa => (Problems.unifT Rho).bind fun ρ => Orc.padLaw.map fun pad => (xa, pad, ρ)
def planted (sb : Sb) (M : Mat) (x : (Rho → Mat) × Orc.Pad × Rho) : Env × Orc.Pad × Rho := (⟨Problems.upd x.1 x.2.2 M, sb⟩, x.2)
theorem same_setUp {X : Type} {R : Reg X Y} (sb : Sb) (M : Mat) (g : Env × Orc.Pad × Rho → QP R Q A α) :
    Same (.coin (setUp (.pure sb) M) g) (.coin draws fun x => g (planted sb M x)) := by
  have hE : ∀ f : Env × Orc.Pad × Rho → Rat, (setUp (.pure sb) M).E f = draws.E fun x => f (planted sb M x) := fun f => by
    simp only [setUp, draws, E_bind, E_pure, E_map]; rfl
  exact ⟨fun _ _ _ _ _ _ => by simp only [QP.born, Prog.run, E_bind]; exact hE _, fun _ _ _ h x hx => h _ (supp_of_pos (by
    rw [hE]; exact E_pos hx (fun _ => one_nonneg _) (by rw [if_pos rfl]; decide +kernel)))⟩
/-- A solver that starts with setUp. -/
theorem uses_setUp {X : Type} {R : Reg X Y} (M : Mat) (g : Env × Orc.Pad × Rho → QP R X Y α)
    (h : ∀ xa pad ρ, W any False k fun sb => g (⟨xa, sb⟩, pad, ρ)) : Uses k fun sb => .coin (setUp (.pure sb) M) g := by
  have up : ∀ {k} {F : Sb → QP R X Y α}, W any False k F → W any True k F := fun h => by
    induction h with
    | ret x => exact .ret x
    | ask q _ ih => exact .ask q ih
    | coin d _ ih => exact .coin d ih
    | meas I _ ih => exact .meas I ih
    | qry u _ ih => exact .qry u ih
    | read c _ ih => exact .read c ih
    | call a σ h _ ih => exact .call a σ h ih
    | more _ h ih => exact .more ih h
    | same a => exact a.elim
  exact uses_of (.same trivial (.coin draws fun x _ => up (h _ x.2.1 x.2.2)) fun sb => same_setUp sb M g)
end MlDsa.Signer.Use
