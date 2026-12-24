import Ml87.Glaze.Centred.Proof.Plants.Plan
import Ml87.Glaze.Centred.Proof.Plants.Fine
-- A copy of `Glaze.Centred.Proof.Plants.Effects` at the constants of ML-DSA-87.
/-! # What each call of the machine changes -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {C : Finset (Party Γ.ρ)}

/-! ## Programs that leave the notes of the safe -/
def Still {E : Type} : Sub π Γ E → Prop | .safe (.deal ..) | .safe (.take ..) | .safe (.greet ..) | .safe (.meet ..) => False | _ => True
/-- No call changes the notes of the safe, and each result meets `P`. -/
def Keeps {α : Type} (P : α → Prop) : Code π D R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Keeps P (k b)
  | .ask x k => Still x ∧ ∀ r, Keeps P (k r)
namespace Keeps
variable {P P' : α → Prop} {S : β → Prop} {p : Code π D R α}
theorem bind {f : α → Code π D R β} (h : Keeps P p) (hf : ∀ a, P a → Keeps S (f a)) : Keeps S (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem pure {a} (h : P a) : Keeps P (pure a : Code π D R α) := h
theorem seq {f : α → Code π D R β} (h : Keeps (fun _ => True) p) (hf : ∀ a, Keeps S (f a)) : Keeps S (p >>= f) := h.bind fun a _ => hf a
theorem map {f : α → β} (h : Keeps (fun a => S (f a)) p) : Keeps S (f <$> p) := h.bind fun _ a => a
theorem mono (h : Keeps P p) (i : ∀ a, P a → P' a) : Keeps P' p := bind_pure p ▸ h.bind (f := Pure.pure) i
theorem all {f : α → β} (h : Keeps (fun _ => True) p) (i : ∀ a, S (f a)) : Keeps S (f <$> p) := map (h.mono fun a _ => i a)
theorem sample (l : PMF α) : Keeps (fun _ => True) (sample l : Code π D R α) := fun _ => trivial
theorem safe {y : Chan π Γ} (h : Still (E := Ext D R) (.safe y)) : Keeps (fun _ => True) (safe y : Code π D R _) := ⟨h, fun _ => trivial⟩
theorem root (i cm G) : Keeps (α := Dig) (fun _ => True) (Plants.safe (.root i cm G) : Code π D R _) := safe (y := .root ..) trivial
theorem put (k w) : Keeps (α := Unit) (fun _ => True) (Plants.safe (.put k w) : Code π D R _) := safe (y := .put ..) trivial
theorem peek : Keeps (α := Tab Ora₅.Ans) (fun _ => True) (Plants.safe .peek : Code π D R _) := safe (y := .peek) trivial
theorem pub (y) : Keeps (fun _ => True) (pub y : Code π D R _) := safe trivial
theorem write (y v) : Keeps (fun _ => True) (write y v : Code π D R _) := safe trivial
theorem offer (x) : Keeps (fun _ => True) (offer x : Code π D R _) := ⟨trivial, fun _ => trivial⟩
theorem stop (v) : Keeps P (stop v : Code π D R α) := ⟨trivial, fun e => e.elim⟩
theorem stopIf (A : Prop) (v) : Keeps (fun _ => ¬ A) (stopIf A v : Code π D R _) := by unfold Plants.stopIf; split <;> [exact stop v; assumption]
theorem ite {c : Prop} [Decidable c] {q : Code π D R α} (h : c → Keeps P p) (h' : ¬ c → Keeps P q) : Keeps P (if c then p else q) := by
  split <;> [exact h ‹_›; exact h' ‹_›]
theorem elim {o : Option β} {f : β → Code π D R α} (h : Keeps P p) (h' : ∀ b, o = some b → Keeps P (f b)) : Keeps P (o.elim p f) := by
  cases o <;> [exact h; exact h' _ rfl]
theorem each {k : ℕ} {f : Fin k → Code π D R α} (h : ∀ l, Keeps (fun _ => True) (f l)) : Keeps (fun _ => True) (each k f) := by
  induction k with
  | zero => trivial
  | succ k ih => exact (h 0).seq fun _ => (ih fun l => h l.succ).seq fun _ => trivial
theorem across [Fintype ι] {f : ι → Code π D R α} (h : ∀ l, Keeps (fun _ => True) (f l)) : Keeps (fun _ => True) (across f) := map (each fun _ => h _)
theorem fetch (i cm y) : Keeps (fun _ => True) (fetch C i cm y : Code π D R _) :=
  ite (fun _ => safe trivial) fun _ => (root ..).seq fun _ => by cases y <;> exact pub _
theorem via {Q : Type} {V : Q → Type} {h : (x : Q) → Code π D R (V x)} (hh : ∀ x, Keeps (fun _ => True) (h x)) (q : Prog Q V α) : Keeps (fun _ => True) (q.via h) := by
  induction q with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask x _ ih => exact (hh x).seq ih
theorem closed (q : Prog Empty Nil α) : Keeps (fun _ => True) (closed q : Code π D R α) := via (·.elim) q
theorem serve {Q : Type} {V : Q → Type} {h : (x : Q) → σ → Code π D R (V x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Keeps (I ·.2) (h x s)) (q : Prog Q V α) {s} (i : I s) :
    Keeps (I ·.2) (q.serve h s) := by
  induction q generalizing s with
  | ret a => exact i
  | draw _ _ ih => exact fun b => ih b i
  | ask x _ ih => exact (hh x s i).bind fun r j => ih r.1 j
theorem ends {k z u} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} (h : Keeps P p) {s : Safe π Γ R₀ × σ} {r} (hr : .inr r ∈ (ends (world C k z u H) p s).support) :
    P r.1 ∧ r.2.1.1 = s.1.1 := by
  induction p generalizing s with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, rfl⟩
  | draw l f ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) hb
  | ask x f ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases y with b | y
    · cases (PMF.mem_support_pure_iff ..).1 hb
    refine (ih y.1 (h.2 _) hb).imp_right fun e => e.trans ?_
    rcases x with x | x | v
    · simp only [world] at hy; split at hy
      · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hy
        cases e
        cases x with
        | deal | take | greet | meet => exact h.1.elim
        | peek | put => cases (PMF.mem_support_pure_iff ..).1 ha; rfl
        | pub | root | use =>
          obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
          exact lawWith_leaves (P := fun r : _ × Notes π Γ.ρ => r.2 = s.1.1) (lv_map (lv_all _ fun _ => rfl)) _ c hc
      · cases (PMF.mem_support_pure_iff ..).1 hy
    · obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 hy; cases e; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hy
end Keeps

/-! ## The machine -/
/-- The states differ in no note. -/
def Alike (m m' : Mach π D R) : Prop :=
  m' = { m with register := m'.register, signed := m'.signed, secrets := m'.secrets, stored := m'.stored, agreed := m'.agreed }
theorem Alike.refl (m : Mach π D R) : Alike m m := rfl
variable (C) in
/-- The state after the answer, before the notes of `after`. -/
def Effect (m m' : Mach π D R) : Inner π Γ → Prop
  | .act i _ (.coin r) => ∃ c, let m₁ := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
      m' = m₁ ∧ ¬ (m₁.Full C r.sid r.cms ∧ m.number r.sid = none) ∨ m₁.Full C r.sid r.cms ∧ m.number r.sid = none ∧ ∃ (h : m.count < R) (coins : Party Γ.ρ → Dig),
        m' = { m₁ with count := m.count + 1, number := update m.number r.sid (some ⟨_, h⟩), coins := update m.coins r.sid coins }
  | .act _ _ (.open r) => m.echo r.sid ≠ none ∧ m' = m ∨ m.echo r.sid = none ∧ ∃ op p,
      let m₁ := { m with echo := update m.echo r.sid (some (r.coms, op)), parts := update m.parts r.sid (some p) }
      m' = m₁ ∨ ∃ kid k x, m.number r.sid = some k ∧ kid ∉ m.named ∧
        m' = { m₁ with keyed := update m.keyed kid (some k), asked := insert x m.asked, named := insert kid m.named }
  | _ => Alike m m'
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr j : ℕ} {z : Stock Γ π R₀} {X : Fin R → Full Γ} {m : Mach π D R}
theorem keeps_asking {m₀} (h : Alike m₀ m) (c x) : Keeps (Alike m₀ ·.2) (asking C j c x m) := by
  have own (x : Ask₅ Γ π) : Keeps (Alike m₀ ·.2) ((fun r => (r.1, { m with register := r.2 })) <$> register (· ∈ C) c x m.register : Code π D R _) :=
    .all (by cases x <;> [trivial; trivial; exact .map (.sample _)]) fun _ => by rw [h]; rfl
  cases x with
  | coins kid y => exact .elim (own _) fun k _ => .seq (.offer (.inr (k, .inl (.inl (.ideal c y))))) fun _ => .elim (own _) fun _ _ => h
  | _ => exact own _
theorem keeps_agreeing {m₀} (h : Alike m₀ m) (i r out l) : Keeps (Alike m₀ ·.2) (agreeing C U j X i r out l m) :=
  .ite (fun _ => .all (.fetch _ _ (.agree ..)) fun _ => h) fun _ => .ite (fun _ => .all (.fetch _ _ (.agree ..)) fun _ => h) fun _ =>
    .all (.elim (.map (.sample _)) fun _ _ => trivial) fun _ => by rw [h]; rfl
theorem keeps_naming (r k) : Keeps (fun m' => m' = m ∨ ∃ kid x, kid ∉ m.named ∧
    m' = { m with keyed := update m.keyed kid (some k), asked := insert x m.asked, named := insert kid m.named }) (naming C U j X r k m) := by
  unfold naming; dsimp only; split
  · refine .seq (.pub (.list ..)) fun _ => .bind (.stopIf ..) fun _ _ => .seq (.pub (.id _)) fun kid => .bind (.stopIf ..) fun _ new => ?_
    exact .seq (.across fun _ => .ite (fun _ => .root ..) fun _ => trivial) fun _ => .seq (.put ..) fun _ => .inr ⟨kid, _, new, rfl⟩
  · exact .inl rfl
theorem keeps_fixing (r) : Keeps (fun m' => ∃ op p, let m₁ := { m with echo := update m.echo r.sid (some (r.coms, op)), parts := update m.parts r.sid (some p) }
    m' = m₁ ∨ ∃ kid k x, m.number r.sid = some k ∧ kid ∉ m.named ∧
      m' = { m₁ with keyed := update m.keyed kid (some k), asked := insert x m.asked, named := insert kid m.named }) (fixing C U j X r m) := by
  refine .seq .peek fun T => ?_
  dsimp only; split
  · next k e =>
    refine .seq (.across fun _ => .ite (fun _ => .fetch _ _ (.mask ..)) fun _ => trivial) fun _ => .ite (fun _ => .seq trivial fun _ => ?_) fun _ =>
      .seq (.offer (.inr (_, .inl (.inr _)))) fun _ => .bind (.stopIf ..) fun _ _ => .seq trivial fun _ => ?_
    all_goals exact .seq (.sample _) fun _ => .ite (fun _ => (keeps_naming r k).mono fun m' h => ⟨_, _,
      h.imp_right fun ⟨kid, x, a, b⟩ => ⟨kid, k, x, by split at e <;> simp_all, a, b⟩⟩) fun _ => ⟨_, _, .inl rfl⟩
  · exact ⟨_, _, .inl rfl⟩
/-- The calls that change the notes of the safe. -/
def Inner.moves (y : Inner π Γ) : Bool := y matches .act _ _ (.deal ..) | .act _ _ (.take ..) | .act _ _ (.greet ..) | .act _ _ (.meet ..)
theorem keeps_answer (y : Inner π Γ) (hy : ¬ y.moves) :
    Keeps (fun r => Effect C m r.2 y) (answer test C U j z X y m) := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact .all (.offer (.inl y)) fun _ => rfl
  · exact .all (.pub _) fun _ => rfl
  · exact keeps_asking (.refl m) c x
  swap
  · exact rfl
  swap
  · refine .all (.ite (fun _ => ?_) fun _ => .elim trivial fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ => rfl
    have := via_accepts' (fun b => (offer (.inl (.inl (.inl b))) : Code π D R _)) call
    simp only [via_call] at this
    rw [← this]; exact .via (fun b => .offer (.inl (.inl (.inl b)))) _
  cases x with
  | deal | take | greet | meet => exact (hy rfl).elim
  | ora y => exact .all (.pub _) fun _ => rfl
  | describe => exact keeps_asking (j := j) (.refl m) _ .describe
  | toss => exact .ite (fun _ => .all (.sample _) fun _ => rfl) fun _ => .seq (.sample _) fun _ => .all (.pub (.coin ..)) fun _ => rfl
  | coin r =>
    have last (c) : Keeps (fun y => Effect C m y.2 (.act i run (.coin r))) (do
        let m : Mach π D R := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
        stopIf (m.Full C r.sid r.cms ∧ R ≤ m.count) false
        (c, ·) <$> numbering C U j X r.sid r.cms m) := by
      refine (Keeps.stopIf ..).bind fun _ room => .map ?_
      unfold numbering; split
      · next h =>
        exact .seq .peek fun _ => .ite (fun _ => .seq (.sample _) fun _ => .seq (.across fun _ => .ite (fun _ => trivial) fun _ =>
          .elim trivial fun _ _ => .map (.root ..)) fun _ => .all (.put ..) fun _ => ⟨c, .inr ⟨h.1, h.2.1, h.2.2, _, rfl⟩⟩)
          fun _ => ⟨c, .inr ⟨h.1, h.2.1, h.2.2, _, rfl⟩⟩
      · next h => exact ⟨c, .inl ⟨rfl, fun a => h ⟨a.1, a.2, lt_of_not_ge fun b => room ⟨a.1, b⟩⟩⟩⟩
    exact .ite (fun _ => (Keeps.sample _).seq fun c => (Keeps.write ..).seq fun _ => last c) fun _ => last _
  | draw | commit | store =>
    simp only [answer, acting, forMembers]
    repeat' first
      | with_reducible refine .ite (fun _ => ?_) fun _ => ?_ | with_reducible refine .elim ?_ fun _ _ => ?_ | with_reducible refine .across fun _ => ?_
      | with_reducible refine .each fun _ => ?_ | with_reducible refine .seq ?_ fun _ => ?_ | with_reducible refine .all ?_ fun _ => ?_ | with_reducible refine .pure ?_
      | with_reducible exact .sample _ | with_reducible exact (Keeps.stopIf ..).mono fun _ _ => trivial | with_reducible exact trivial
      | exact .fetch _ _ (.piece ..) | exact .fetch _ _ (.noise ..) | exact .fetch _ _ (.mask ..) | exact .fetch _ _ (.pair ..)
      | exact ⟨trivial, fun _ => trivial⟩ | exact rfl | (show Alike ..; split <;> rfl)
  | agree r l => exact keeps_agreeing (.refl m) ..
  | check r agree => exact .map (.serve (I := Alike m) (fun l _ h => keeps_agreeing h ..) _ (.refl m))
  | «open» r =>
    have last (m') (h : Effect C m m' (.act i run (.open r))) : Keeps (fun y => Effect C m y.2 (.act i run (.open r))) (if j ≤ 1 then pure ((m'.secrets (i, r.cm)).op, m') else do
        let y := (m'.parts r.sid).elim 0 (· i); let op : Opened₅ := (y.1, y.2, ← sample (Common.unif B32))
        (fun _ => (op, m')) <$> write (.commit r.sid i op) r.com : Code π D R (Opened₅ × _)) :=
      .ite (fun _ => h) fun _ => .seq (.sample _) fun _ => .all (.write (.commit ..) _) fun _ => h
    exact .ite (fun e => (keeps_fixing r).bind fun _ h => last _ (.inr ⟨e, h⟩)) fun e => last _ (.inl ⟨e, rfl⟩)
  | sign t => exact .all (.closed _) fun _ => rfl
  | verify | load => exact rfl
  | session kid y =>
    refine .ite (fun _ => .elim rfl fun s _ => .map (.mono (.serve (I := Alike m) (fun x m' h => ?_) _ (.refl m)) fun r h => ?_)) fun _ =>
      .elim rfl fun k _ => .all (.offer (.inr (k, .inl (.inl (.step i run y))))) fun _ => rfl
    · rcases x with x | x
      exacts [.all (.offer (.inl x)) fun _ => h, keeps_asking h _ (.coins kid x)]
    · show Alike ..; rw [h]; rfl

end Glaze.Game.Generated.Plants
