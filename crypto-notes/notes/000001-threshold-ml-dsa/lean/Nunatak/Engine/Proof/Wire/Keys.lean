import Nunatak.Engine.Proof.Wire.Bytes
import Common.Tools.Law
/-! # The keys that the engine notes, with random seeds

With no slip, each name has one request, and the keys of the hidden seeds read at their own names are noted, are distinct and
are not among the forger's. This file shows that each part of a step of the engine that leaves the runs alone keeps this. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
variable {F : Field₂} {M : EtaMac}

section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (m : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact m a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_any {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_seq (leaves_true p) fun a _ => hf a
theorem leaves_map {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P' (f a)) p) : Leaves P' (f <$> p) :=
  leaves_seq h fun _ a => a
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_any (g x) fun b => ih b (h b)
theorem leaves_still {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
    (hk : ∀ x, Leaves (fun r => r.2 = s) (k x s)) : Leaves (fun r => P r.1 ∧ r.2 = s) (p.serve k s) := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_seq (hk x) fun r e => by rw [e]; exact ih _ (h _)
end Leaves

/-! ## The notes of the hook -/
/-- Each name has one request. -/
def One (ns : List (Request × Sid)) : Prop := ∀ x ∈ ns, ∀ y ∈ ns, x.2 = y.2 → x.1 = y.1
/-- A key that the honest parties use of the seed at a pair and a name. -/
def KeyAt (ns : List (Request × Sid)) (st : RandState F M) (x : Party × Sid) (k : B32) : Prop :=
  ∃ v rq, st.seeds x = some v ∧ (rq, x.2) ∈ ns ∧ k ∈ keysOf (pieceLackedBy rq.plan.roles x.1) v
/-- The keys of each seed read at its own name are noted, apart from those of the other such seeds unless two notes meet. -/
structure Noted (ns : List (Request × Sid)) (st : RandState F M) : Prop where
  has : ∀ x ∈ st.readSeeds, (∃ v, st.seeds x = some v) ∧ ∃ rq, (rq, x.2) ∈ ns
  mem : ∀ x ∈ st.readSeeds, ∀ k, KeyAt ns st x k → k ∈ st.hiddenKeys
  apart : st.hiddenKeys.Nodup → ∀ x ∈ st.readSeeds, ∀ x' ∈ st.readSeeds, ∀ k, KeyAt ns st x k → KeyAt ns st x' k → x = x'
/-- The hook's tables only grow. -/
structure Grows (st st' : RandState F M) : Prop where
  seeds : ∀ x v, st.seeds x = some v → st'.seeds x = some v
  read : st.readSeeds ⊆ st'.readSeeds
theorem Grows.refl (st : RandState F M) : Grows st st := ⟨fun _ _ h => h, fun _ h => h⟩
theorem Grows.trans {a b c : RandState F M} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨fun x v e => h'.seeds x v (h.seeds x v e), fun _ e => h'.read (h.read e)⟩
/-- Reads of seeds for a request and its name. -/
def Reads (rq : Request) (sd : Sid) (st st' : RandState F M) : Prop :=
  Grows st st' ∧ ∀ ns, One ns → (rq, sd) ∈ ns → Noted ns st → Noted ns st'
theorem Reads.refl (rq : Request) (sd : Sid) (st : RandState F M) : Reads rq sd st st := ⟨.refl _, fun _ _ _ h => h⟩
theorem Reads.trans {rq sd} {a b c : RandState F M} (h : Reads rq sd a b) (h' : Reads rq sd b c) : Reads rq sd a c :=
  ⟨h.1.trans h'.1, fun ns o m n => h'.2 ns o m (h.2 ns o m n)⟩
theorem reads_draw (rq : Request) (sd : Sid) {st : RandState F M} {x : Party × Sid} (h : st.seeds x = none) (v : Seed F M) :
    Reads rq sd st { st with seeds := update st.seeds x (some v) } := by
  have old : ∀ y w, st.seeds y = some w → update st.seeds x (some v) y = some w := fun y w e => by
    rw [update_of_ne (fun e' => by rw [e', h] at e; cases e), e]
  refine ⟨⟨old, fun _ h => h⟩, fun ns _ _ n => ?_⟩
  have back : ∀ y ∈ st.readSeeds, ∀ k, KeyAt ns { st with seeds := update st.seeds x (some v) } y k → KeyAt ns st y k := by
    rintro y hy k ⟨w, rq', e, m, hk⟩
    obtain ⟨⟨w', e'⟩, -⟩ := n.has y hy
    have := (old y w' e').symm.trans e; cases this; exact ⟨_, rq', e', m, hk⟩
  exact ⟨fun y hy => ⟨(n.has y hy).1.imp fun w e => old y w e, (n.has y hy).2⟩, fun y hy k e => n.mem y hy k (back y hy k e),
    fun d y hy y' hy' k e e' => n.apart d y hy y' hy' k (back y hy k e) (back y' hy' k e')⟩
theorem reads_note (rq : Request) {p : Party} {sd : Sid} {st : RandState F M} {v : Seed F M} (h : st.seeds (p, sd) = some v) :
    Reads rq sd st { st with readSeeds := st.readSeeds ++ [(p, sd)],
                             hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v } := by
  refine ⟨⟨fun _ _ e => e, fun _ e => List.mem_append_left _ e⟩, fun ns o m n => ?_⟩
  have new : ∀ k, KeyAt ns st (p, sd) k → k ∈ keysOf (pieceLackedBy rq.plan.roles p) v := by
    rintro k ⟨w, rq', e, m', hk⟩
    have e1 : rq' = rq := o _ m' _ m rfl
    rw [h] at e; cases e; rwa [e1] at hk
  refine ⟨fun y hy => ?_, fun y hy k e => ?_, fun d y hy y' hy' k e e' => ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact n.has y hy
    · rw [List.mem_singleton.1 hy]; exact ⟨⟨v, h⟩, rq, m⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ (n.mem y hy k e)
    · rw [List.mem_singleton.1 hy] at e; exact List.mem_append_right _ (new k e)
  · have dj := (List.nodup_append.1 d).2.2
    rcases List.mem_append.1 hy with hy | hy <;> rcases List.mem_append.1 hy' with hy' | hy'
    · exact n.apart (List.nodup_append.1 d).1 y hy y' hy' k e e'
    · rw [List.mem_singleton.1 hy'] at e'; exact absurd rfl (dj k (n.mem y hy k e) k (new k e'))
    · rw [List.mem_singleton.1 hy] at e; exact absurd rfl (dj k (n.mem y' hy' k e') k (new k e))
    · rw [List.mem_singleton.1 hy, List.mem_singleton.1 hy']
theorem Noted.names {ns ns' : List (Request × Sid)} {st : RandState F M} (n : Noted ns st) (s : ns ⊆ ns') (o : One ns') :
    Noted ns' st := by
  have back : ∀ y ∈ st.readSeeds, ∀ k, KeyAt ns' st y k → KeyAt ns st y k := by
    rintro y hy k ⟨w, rq', e, m, hk⟩
    obtain ⟨rq, m'⟩ := (n.has y hy).2
    have : rq' = rq := o _ m _ (s m') rfl
    exact ⟨w, rq, e, m', this ▸ hk⟩
  exact ⟨fun y hy => ⟨(n.has y hy).1, (n.has y hy).2.imp fun _ m => s m⟩, fun y hy k e => n.mem y hy k (back y hy k e),
    fun d y hy y' hy' k e e' => n.apart d y hy y' hy' k (back y hy k e) (back y' hy' k e')⟩

/-! ## Parts of a step that leave the runs alone -/
/-- What holds of names and keys while no slip came. -/
structure Keys (z : RState F M) (st : RandState F M) : Prop where
  one : One z.names
  noted : Noted z.names st
  nodup : st.hiddenKeys.Nodup
  apart : ∀ k ∈ z.forgerKeys, k ∉ st.hiddenKeys
/-- A part of a step that leaves the runs alone. -/
structure Ext (z : RState F M) (st : RandState F M) (z' : RState F M) (st' : RandState F M) : Prop where
  runs : z'.runs = z.runs
  live : z'.slips = [] → z.slips = []
  names : z.names ⊆ z'.names
  forger : z.forgerKeys ⊆ z'.forgerKeys
  grows : Grows st st'
  keys : z'.slips = [] → Keys z st → Keys z' st'
theorem Ext.refl (z : RState F M) (st : RandState F M) : Ext z st z st :=
  ⟨rfl, id, fun _ h => h, fun _ h => h, .refl _, fun _ h => h⟩
theorem Ext.trans {z₁ z₂ z₃ : RState F M} {s₁ s₂ s₃ : RandState F M} (a : Ext z₁ s₁ z₂ s₂) (b : Ext z₂ s₂ z₃ s₃) :
    Ext z₁ s₁ z₃ s₃ :=
  ⟨b.runs.trans a.runs, fun h => a.live (b.live h), fun _ h => b.names (a.names h), fun _ h => b.forger (a.forger h),
    a.grows.trans b.grows, fun l k => b.keys l (a.keys (b.live l) k)⟩
/-- A change of fields that the notes do not read. -/
theorem Ext.of_eq {z z' : RState F M} {st st' : RandState F M} (h1 : z'.runs = z.runs) (h2 : z'.slips = z.slips)
    (h3 : z'.names = z.names) (h4 : z'.forgerKeys = z.forgerKeys) (h5 : st'.seeds = st.seeds) (h6 : st'.readSeeds = st.readSeeds)
    (h7 : st'.hiddenKeys = st.hiddenKeys) : Ext z st z' st' := by
  refine ⟨h1, h2 ▸ id, h3 ▸ fun _ h => h, h4 ▸ fun _ h => h, ⟨h5 ▸ fun _ _ h => h, h6 ▸ fun _ h => h⟩, fun _ k => ?_⟩
  refine ⟨h3 ▸ k.one, ⟨?_, ?_, ?_⟩, h7 ▸ k.nodup, by rw [h4, h7]; exact k.apart⟩
  · rw [h3, h5, h6]; exact k.noted.has
  · simp only [KeyAt, h3, h5, h6, h7]; exact k.noted.mem
  · simp only [KeyAt, h3, h5, h6, h7]; exact k.noted.apart
theorem slip_live {z : RState F M} {k : SlipKind} {b : Prop} (h : (z.slip k b).slips = []) : ¬ b ∧ z.slip k b = z := by
  by_cases hb : b <;> simp_all [RState.slip]
theorem slip_runs (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).runs = z.runs := by
  unfold RState.slip; split <;> rfl
theorem ext_slip (z : RState F M) (st : RandState F M) (k : SlipKind) (b : Prop) : Ext z st (z.slip k b) st := by
  by_cases hb : b
  · refine ⟨slip_runs .., fun h => ?_, ?_, ?_, .refl _, fun h => ?_⟩ <;> simp_all [RState.slip]
  · rw [RState.slip, if_neg hb]; exact .refl _ _
theorem ext_named (z : RState F M) (st : RandState F M) (rq : Request) (sd : Sid) :
    Ext z st (z.named rq sd) st ∧ (rq, sd) ∈ (z.named rq sd).names := by
  have key : ∀ z : RState F M, Ext z st { z.slip .clash (z.clash rq sd) with names := z.names ++ [(rq, sd)] } st := fun z => by
    refine ⟨slip_runs .., (ext_slip z st _ _).live, fun _ h => List.mem_append_left _ h, (ext_slip z st _ _).forger, .refl _,
      fun l k => ?_⟩
    obtain ⟨nb, e⟩ := slip_live l
    have o : One (z.names ++ [(rq, sd)]) := by
      intro x hx y hy e
      rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
      · exact k.one x hx y hy e
      · rw [List.mem_singleton.1 hy] at e ⊢; by_contra ne; exact nb (.inl ⟨x, hx, e, ne⟩)
      · rw [List.mem_singleton.1 hx] at e ⊢; by_contra ne; exact nb (.inl ⟨y, hy, e.symm, fun e' => ne e'.symm⟩)
      · rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
    exact ⟨o, k.noted.names (fun _ h => List.mem_append_left _ h) o, k.nodup, by rw [e]; exact k.apart⟩
  refine ⟨?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
  unfold RState.named
  split
  · exact (Ext.of_eq (z := z) (z' := z.reads rq.plan) rfl rfl rfl rfl rfl rfl rfl).trans (key _)
  · exact key _
/-- New keys of the forger and reads of seeds, with the check after them. -/
theorem ext_check {z z' : RState F M} {st st' : RandState F M} (h1 : z'.runs = z.runs) (h2 : z'.slips = z.slips)
    (h3 : z'.names = z.names) (h4 : z.forgerKeys ⊆ z'.forgerKeys) (g : Grows st st')
    (n : z.slips = [] → One z.names → Noted z.names st → Noted z.names st') : Ext z st (z'.keyCheck st'.hiddenKeys) st' := by
  have e := ext_slip z' st' .key ((∃ k ∈ z'.forgerKeys, k ∈ st'.hiddenKeys) ∨ ¬ st'.hiddenKeys.Nodup)
  refine ⟨e.runs.trans h1, fun l => h2 ▸ e.live l, h3 ▸ e.names, fun _ h => e.forger (h4 h), g, fun l k => ?_⟩
  obtain ⟨nb, e'⟩ := slip_live l
  have l0 : z.slips = [] := h2 ▸ e.live l
  unfold RState.keyCheck; rw [e']
  push_neg at nb
  exact ⟨h3 ▸ k.one, h3 ▸ n l0 k.one k.noted, nb.2, nb.1⟩

/-! ## The hook with random seeds -/
section Hook
variable [EarlyRule] {W : World} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
  {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey}
theorem run_still {α : Type} {P : α → Prop} {p : Engine.Ask F M α} (h : Leaves P p) (st : RandState F M) :
    Leaves (fun r => P r.1 ∧ r.2 = st) ((Hook.random W c a s piece Fpr keys).run p st) :=
  leaves_still h fun _ => leaves_map (leaves_mono (leaves_true _) fun _ _ => rfl)
theorem src_reads (p : Party) (o : Option Request) (sd' : Sid) (st : RandState F M) {rq : Request} {sd : Sid}
    (ho : o = none ∨ (o = some rq ∧ sd' = sd)) :
    Leaves (fun r => Reads rq sd st r.2 ∧ (hiddenKey c p → o.isSome → (p, sd') ∈ r.2.readSeeds) ∧
      (¬ hiddenKey c p → r.1 = Fpr (keys p) sd')) ((Hook.random W c a s piece Fpr keys).src p o sd' st) := by
  simp only [Hook.random]
  split
  · rename_i hk
    have nt : ∀ (rq' : Request) (v : Seed F M) (st' : RandState F M), o = some rq' → Reads rq sd st st' →
        st'.seeds (p, sd') = some v → let st'' := (if (p, sd') ∈ st'.readSeeds then st' else
          { st' with readSeeds := st'.readSeeds ++ [(p, sd')],
                     hiddenKeys := st'.hiddenKeys ++ keysOf (pieceLackedBy rq'.plan.roles p) v })
        Reads rq sd st st'' ∧ (p, sd') ∈ st''.readSeeds := by
      intro rq' v st' e r e'
      rcases ho with rfl | ⟨rfl, rfl⟩ <;> cases e
      dsimp only; split
      · exact ⟨r, by assumption⟩
      · exact ⟨r.trans (reads_note rq e'), by simp⟩
    rcases e : st.seeds (p, sd') with _ | v <;> rcases o with _ | rq'
    · exact fun v => ⟨reads_draw rq sd e v, fun _ h => by simp at h, fun h => absurd hk h⟩
    · exact fun v => have := nt rq' v _ rfl (reads_draw rq sd e v) (by simp); ⟨this.1, fun _ _ => this.2, fun h => absurd hk h⟩
    · exact ⟨.refl .., fun _ h => by simp at h, fun h => absurd hk h⟩
    · exact have := nt rq' v _ rfl (.refl ..) e; ⟨this.1, fun _ _ => this.2, fun h => absurd hk h⟩
  · rename_i hk
    exact ⟨.refl .., fun h => absurd h hk, fun _ => rfl⟩
theorem fetch_reads (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => Reads rq sd st r.2 ∧ (hiddenKey c p → (p, sd) ∈ r.2.readSeeds) ∧
      (¬ hiddenKey c p → r.1 sd = Fpr (keys p) sd)) ((Hook.random W c a s piece Fpr keys).fetch p rq sd st) := by
  have fold : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M) × RandState F M),
      Leaves (fun r => Reads rq sd acc.2 r.2) (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) (x : Sid × Fin cap) => do
        let (v, s) ← (Hook.random W c a s piece Fpr keys).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc) := by
    intro l
    induction l with
    | nil => intro acc; exact .refl ..
    | cons x l ih =>
      intro acc
      rw [List.foldlM_cons, bind_assoc]
      refine leaves_seq (src_reads p none x.1 acc.2 (rq := rq) (sd := sd) (.inl rfl)) fun r hr => ?_
      exact leaves_mono (ih _) fun _ h => hr.1.trans h
  unfold Hook.fetch
  refine leaves_seq (src_reads p (some rq) sd st (.inr ⟨rfl, rfl⟩)) fun r hr => ?_
  refine leaves_seq (fold _ ([], r.2)) fun r' hr' => ?_
  exact ⟨hr.1.trans hr', fun h => hr'.1.read (hr.2.1 h rfl), fun h => by simpa using hr.2.2 h⟩
/-- The exchange key of a batch is noted: as a hidden key, or as one of the forger's. -/
def KeyRead (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (z : RState F M) (st : RandState F M)
    (roles : Roles) (sd : Sid) : Prop :=
  (hiddenKey c (roles 0) → (roles 0, sd) ∈ st.readSeeds) ∧
  (¬ hiddenKey c (roles 0) → (Fpr (keys (roles 0)) sd).exchangeMac ∈ z.forgerKeys)
theorem seedsZ_ext {rq : Request} {sd : Sid} {z : RState F M} (st : RandState F M) (m : z.slips = [] → (rq, sd) ∈ z.names) :
    Leaves (fun r => Ext z st r.2.1 r.2.2 ∧ KeyRead c Fpr keys r.2.1 r.2.2 rq.plan.roles sd)
      ((Hook.random W c a s piece Fpr keys).seedsZ c rq sd z st) := by
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc, pure_bind]
  refine leaves_seq (fetch_reads _ rq sd st) fun r0 h0 => leaves_seq (fetch_reads _ rq sd r0.2) fun r1 h1 =>
    leaves_seq (fetch_reads _ rq sd r1.2) fun r2 h2 => ?_
  have rd := (h0.1.trans h1.1).trans h2.1
  have e : Ext z st ((z.known c rq sd ![r0.1, r1.1, r2.1]).keyCheck r2.2.hiddenKeys) r2.2 :=
    ext_check rfl rfl rfl (fun _ h => by simp [RState.known, h]) rd.1 fun l o n => rd.2 _ o (m l) n
  refine ⟨e, fun h => h2.2.1 h, fun h => ?_⟩
  refine (ext_slip _ r2.2 _ _).forger ?_
  have h' : ¬ hiddenKey c (rq.plan.roles (lacking 2)) := h
  have e2 := h2.2.2 h'
  simp only [RState.known, if_neg h', List.mem_append]
  refine .inr ?_
  simp only [keysOf, Matrix.cons_val]
  simp [e2]; rfl
end Hook
end Nunatak.Engine.Wire
