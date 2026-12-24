import Sylvanite.Proof.Math.Passwords.RaidFreeCall
/-! Relational triples for the raid on cells, under a fixed oracle and lazily drawn cells. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Nm Z)
variable [Channel]

abbrev CQ := ((ℕ × Nm) × Z) ⊕ ℕ
abbrev Cells := Log CQ fun _ => Block
noncomputable def cellH : ∀ q : EnvQ, Cells → PMF (EnvR q × Cells)
  | .inl q, L => ro (unif _) (.inl q.2) L
  | .inr k, L => ro (unif _) (.inr k) L

/-- Equal tags and nonces; pads that differ by `δ` of their nonce, which is the difference of the data keys for
the nonce of a record; `l` holds all nonces in use. -/
structure RL' (F : Fr) (δ : Bytes → Bytes) (l : List Bytes) (L L' : Cells) : Prop where
  len : ∀ n, (δ n).length = 32
  tag : ∀ n fs, L'.get (.inl (n, true, fs)) = L.get (.inl (n, true, fs))
  non : ∀ k, L'.get (.inr k) = L.get (.inr k)
  pad : ∀ n fs, Option.Rel (fun a a' => first 32 a' = xor (δ (fs.headD [])) (first 32 a) ∧ fs.headD [] ∈ l)
    (L.get (.inl (n, false, fs))) (L'.get (.inl (n, false, fs)))
  key : ∀ k b, L.get (.inr k) = some b → first 32 b ∈ l ∧ ∃ (i : ℕ) (y : Bytes), F.idx[i]? = some (y, k) ∧ F.ks[i]? = some (δ (first 32 b))

def RL (F : Fr) (m : ℕ) (L L' : Cells) : Prop := ∃ δ l, l.length ≤ m ∧ RL' F δ l L L'

theorem RL.mono {F m m' L L'} (h : RL F m L L') (e : m ≤ m') : RL F m' L L' :=
  let ⟨δ, l, a, b⟩ := h; ⟨δ, l, a.trans e, b⟩

theorem RL.frame {F F' m L L'} (h : RL F m L L') (hi : F.idx <+: F'.idx) (hk : F.ks <+: F'.ks) : RL F' m L L' := by
  obtain ⟨δ, l, a, b⟩ := h
  refine ⟨δ, l, a, b.len, b.tag, b.non, b.pad, fun k c e => ⟨(b.key k c e).1, ?_⟩⟩
  obtain ⟨i, y, e1, e2⟩ := (b.key k c e).2
  obtain ⟨_, e⟩ := hi
  obtain ⟨_, e'⟩ := hk
  refine ⟨i, y, ?_, ?_⟩
  · rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e1).1, e1]
  · rw [← e', List.getElem?_append_left (List.getElem?_eq_some_iff.1 e2).1, e2]

theorem rel_imp {α β} {R T : α → β → Prop} {o o'} (h : Option.Rel R o o') (e : ∀ a b, R a b → T a b) : Option.Rel T o o' := by
  cases h; exacts [.some (e _ _ ‹_›), .none]

theorem get_cons (L : Cells) (z : CQ) (a c) : Log.get (⟨z, a⟩ :: L) c = if c = z then some a else L.get c := by
  split_ifs with e
  · subst e; simp
  · exact Log.get_cons_ne e _ _

theorem RL'.more {F δ l L L'} (h : RL' F δ l L L') (x) : RL' F δ (x :: l) L L' :=
  ⟨h.len, h.tag, h.non, fun n fs => rel_imp (h.pad n fs) fun _ _ e => ⟨e.1, .tail _ e.2⟩,
    fun k b e => ⟨.tail _ (h.key k b e).1, (h.key k b e).2⟩⟩

theorem RL'.cons {F δ l L L'} (h : RL' F δ l L L') (n : ℕ × Nm) (z : Z) (a a' : Block) (e : z.1 = true → a' = a)
    (e' : z.1 = false → first 32 a' = xor (δ (z.2.headD [])) (first 32 a) ∧ z.2.headD [] ∈ l) :
    RL' F δ l (⟨.inl (n, z), a⟩ :: L) (⟨.inl (n, z), a'⟩ :: L') := by
  refine ⟨h.len, fun n' fs => ?_, fun k => ?_, fun n' fs => ?_, fun k b c => ?_⟩
  · rw [get_cons, get_cons]; split_ifs with c
    · cases c; rw [e rfl]
    · exact h.tag ..
  · rw [get_cons, get_cons, if_neg (by simp), if_neg (by simp)]; exact h.non k
  · rw [get_cons, get_cons]; split_ifs with c
    · cases c; exact .some (e' rfl)
    · exact h.pad ..
  · rw [get_cons, if_neg (by simp)] at c; exact h.key k b c

theorem RL'.nonce {F δ l L L'} (h : RL' F δ l L L') {i : ℕ} {y k κ} (hi : F.idx[i]? = some (y, k)) (hk : F.ks[i]? = some κ)
    (hκ : κ.length = 32) (b : Block) (hb : first 32 b ∉ l) :
    RL' F (Function.update δ (first 32 b) κ) (first 32 b :: l) (⟨.inr k, b⟩ :: L) (⟨.inr k, b⟩ :: L') := by
  have u : ∀ n ∈ l, Function.update δ (first 32 b) κ n = δ n := fun n hn =>
    Function.update_of_ne (by rintro rfl; exact hb hn) ..
  refine ⟨fun n => ?_, fun n' fs => ?_, fun k => ?_, fun n' fs => ?_, fun k' c e => ?_⟩
  · by_cases e : n = first 32 b
    · subst e; simpa
    · rw [Function.update_of_ne e]; exact h.len n
  · rw [get_cons, get_cons, if_neg (by simp), if_neg (by simp)]; exact h.tag ..
  · rw [get_cons, get_cons, h.non]
  · rw [get_cons, get_cons, if_neg (by simp), if_neg (by simp)]
    exact rel_imp (h.pad n' fs) fun _ _ e => ⟨by rw [u _ e.2]; exact e.1, .tail _ e.2⟩
  · rw [get_cons] at e; split_ifs at e with d
    · cases d; cases e; exact ⟨.head _, i, y, hi, by simpa⟩
    · obtain ⟨a, j, y, e1, e2⟩ := h.key k' c e
      exact ⟨.tail _ a, j, y, e1, by rw [u _ a]; exact e2⟩

/-- The data of the triples. -/
structure Ctx {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) (blank : O) where
  ρ : Type
  g : ∀ q : (ef.model blank).E ⊕ Pw.X, ρ → PMF (SumR (ef.model blank).RE (RX O) q × ρ)
  f : Bytes → Block
  fixed : ∀ s t, g (.inr (.inl s)) t = PMF.pure (f s, t)
  Q : ℕ

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (π : Par) (F : Fr) (C : Ctx ef blank) {α β γ δ : Type}

noncomputable def Ctx.run (c : MA ef blank α) (t : C.ρ) (L : Cells) : PMF (α × C.ρ × Cells) :=
  c.run (prodH C.g cellH) (t, L)

/-- Related results and states, except with probability `ε`, and at most `n` new pads. -/
def Tri (ε : ℝ≥0∞) (n : ℕ) (c : Hon ℕ St' ℕ α) (c' : Hon ℕ St' ℕ β) (Φ : α → β → Prop) : Prop :=
  ∀ m s s' t L L', RT π F s s' → RL F m L L' → m + n ≤ C.Q →
    Lift (fun o o' => Φ o.1.1 o'.1.1 ∧ RT π F o.1.2 o'.1.2 ∧ o.2.1 = o'.2.1 ∧ RL F (m + n) o.2.2 o'.2.2) ε
      (C.run (c.sim (tcall ef ob blank hard S X ver π true) s) t L)
      (C.run (c'.sim (tcall ef ob blank hard S X ver π true) s') t L')

def ER (Φ : α → β → Prop) : Except Err α → Except Err β → Prop
  | .ok a, .ok b => Φ a b
  | .error e, .error e' => e = e'
  | _, _ => False

structure PTri (ε : ℝ≥0∞) (n : ℕ) (c : Party ℕ St' ℕ α) (c' : Party ℕ St' ℕ β) (Φ : α → β → Prop) : Prop where
  run : Tri hard S X ver π F C ε n c.run c'.run (ER Φ)

variable {hard S X ver π F C} {ε ε' : ℝ≥0∞} {n n' : ℕ} {Φ : α → β → Prop} {Ψ : γ → δ → Prop}

namespace Tri
variable {c : Hon ℕ St' ℕ α} {c' : Hon ℕ St' ℕ β}
theorem pure' {a b} (h : Φ a b) : Tri hard S X ver π F C ε n (pure a) (pure b) Φ :=
  fun _ _ _ _ _ _ hs hL _ => .pure ⟨h, hs, rfl, hL.mono (Nat.le_add_right ..)⟩ _
theorem bind {f : α → Hon ℕ St' ℕ γ} {f' : β → Hon ℕ St' ℕ δ} (h : Tri hard S X ver π F C ε n c c' Φ)
    (hf : ∀ a b, Φ a b → Tri hard S X ver π F C ε' n' (f a) (f' b) Ψ) : Tri hard S X ver π F C (ε + ε') (n + n') (c >>= f) (c' >>= f') Ψ := by
  intro m s s' t L L' hs hL hm
  simp only [Ctx.run, Comp.sim_bind, Comp.run_bind]
  refine (h m s s' t L L' hs hL (by omega)).bind ?_
  rintro ⟨⟨a, u⟩, t, K⟩ - ⟨⟨b, u'⟩, _, K'⟩ - ⟨e, hu, ⟨⟩, hK⟩
  rw [← add_assoc]
  exact hf a b e _ _ _ _ _ _ hu hK (by omega)
theorem zb {f : α → Hon ℕ St' ℕ γ} {f' : β → Hon ℕ St' ℕ δ} (h : Tri hard S X ver π F C 0 0 c c' Φ)
    (hf : ∀ a b, Φ a b → Tri hard S X ver π F C ε n (f a) (f' b) Ψ) : Tri hard S X ver π F C ε n (c >>= f) (c' >>= f') Ψ := by simpa using h.bind hf
theorem bz {f : α → Hon ℕ St' ℕ γ} {f' : β → Hon ℕ St' ℕ δ} (h : Tri hard S X ver π F C ε n c c' Φ)
    (hf : ∀ a b, Φ a b → Tri hard S X ver π F C 0 0 (f a) (f' b) Ψ) : Tri hard S X ver π F C ε n (c >>= f) (c' >>= f') Ψ := by simpa using h.bind hf
theorem map {f : α → γ} {f' : β → δ} (h : Tri hard S X ver π F C ε n c c' Φ) (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    Tri hard S X ver π F C ε n (f <$> c) (f' <$> c') Ψ := h.bz fun a b e => pure' (hf a b e)
theorem mono {Φ' : α → β → Prop} (h : Tri hard S X ver π F C ε n c c' Φ) (hf : ∀ a b, Φ a b → Φ' a b) : Tri hard S X ver π F C ε n c c' Φ' := by
  simpa using h.map (f := id) (f' := id) hf
theorem weak (h : Tri hard S X ver π F C 0 0 c c' Φ) : Tri hard S X ver π F C ε n c c' Φ := by simpa using h.zb (f := pure) (f' := pure) fun _ _ e => pure' e
theorem of_bis {q q' : Pw.Call ℕ St' ℕ} {Φ : q.Ans → q'.Ans → Prop}
    (h : ∀ s s', RT π F s s' → BisL (fun o o' => Φ o.1 o'.1 ∧ RT π F o.2 o'.2) ((tcall ef ob blank hard S X ver π true) q s) ((tcall ef ob blank hard S X ver π true) q' s')) :
    Tri hard S X ver π F C 0 0 (Comp.ask q) (Comp.ask q') Φ := by
  intro m s s' t L L' hs hL _
  rw [Comp.sim_ask, Comp.sim_ask]
  refine ((h s s' hs).lift C.g cellH t L L').mono ?_ le_rfl
  rintro _ _ ⟨⟨a, b⟩, c, rfl, rfl⟩
  exact ⟨a, b, c, hL⟩

/-- A program that finalizes nothing and draws no bytes has equal results on both sides. -/
theorem same {P : α → Prop} {c : Hon ℕ St' ℕ α} (h : Sp { fin := 1, rand := 1 } P c 0) : Tri hard S X ver π F C 0 0 c c fun a b => a = b ∧ P a := by
  induction c with
  | pure a => exact pure' ⟨rfl, h⟩
  | query q k ih =>
    refine zb (c := Comp.ask q) (c' := Comp.ask q) (of_bis (Φ := fun a b => a = b ∧ q.fit a) fun _ _ e => call_bis q ?_ (fun _ => ?_) e) ?_
    · rintro j r rfl; exact absurd h.1 (by simp [Price.of])
    · rintro j rfl; exact absurd h.1 (by simp [Price.of])
    · rintro a _ ⟨rfl, e⟩; exact ih a (by simpa using h.2 a e)
  | sample p k ih =>
    intro m s s' t L L' hs hL hm
    exact .bind_same _ fun b e => ih b (h b e) m s s' t L L' hs hL hm
end Tri

namespace PTri
variable {c : Party ℕ St' ℕ α} {c' : Party ℕ St' ℕ β}
theorem pure' {a b} (h : Φ a b) : PTri hard S X ver π F C ε n (pure a) (pure b) Φ := ⟨.pure' h⟩
theorem throw' (e) : PTri hard S X ver π F C ε n (throw e) (throw e) Φ := ⟨.pure' rfl⟩
theorem bind {f : α → Party ℕ St' ℕ γ} {f' : β → Party ℕ St' ℕ δ} (h : PTri hard S X ver π F C ε n c c' Φ)
    (hf : ∀ a b, Φ a b → PTri hard S X ver π F C ε' n' (f a) (f' b) Ψ) : PTri hard S X ver π F C (ε + ε') (n + n') (c >>= f) (c' >>= f') Ψ :=
  ⟨h.run.bind fun a b e => by
    rcases a with a | a <;> rcases b with b | b
    exacts [.pure' e, e.elim, e.elim, (hf a b e).run]⟩
theorem zb {f : α → Party ℕ St' ℕ γ} {f' : β → Party ℕ St' ℕ δ} (h : PTri hard S X ver π F C 0 0 c c' Φ)
    (hf : ∀ a b, Φ a b → PTri hard S X ver π F C ε n (f a) (f' b) Ψ) : PTri hard S X ver π F C ε n (c >>= f) (c' >>= f') Ψ := by simpa using h.bind hf
theorem bz {f : α → Party ℕ St' ℕ γ} {f' : β → Party ℕ St' ℕ δ} (h : PTri hard S X ver π F C ε n c c' Φ)
    (hf : ∀ a b, Φ a b → PTri hard S X ver π F C 0 0 (f a) (f' b) Ψ) : PTri hard S X ver π F C ε n (c >>= f) (c' >>= f') Ψ := by simpa using h.bind hf
theorem map {f : α → γ} {f' : β → δ} (h : PTri hard S X ver π F C ε n c c' Φ) (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    PTri hard S X ver π F C ε n (f <$> c) (f' <$> c') Ψ := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bz fun a b e => pure' (hf a b e)
theorem mono {Φ' : α → β → Prop} (h : PTri hard S X ver π F C ε n c c' Φ) (hf : ∀ a b, Φ a b → Φ' a b) : PTri hard S X ver π F C ε n c c' Φ' := by
  simpa using h.map (f := id) (f' := id) hf
theorem same {P : α → Prop} {c : Party ℕ St' ℕ α} (h : SpP { fin := 1, rand := 1 } P c 0) : PTri hard S X ver π F C 0 0 c c fun a b => a = b ∧ P a :=
  ⟨(Tri.same h.run).mono fun a _ e => by rcases e with ⟨rfl, e⟩; cases a; exacts [rfl, ⟨rfl, e⟩]⟩
theorem call {q q' : Pw.Call ℕ St' ℕ} {Φ : q.Ans → q'.Ans → Prop} (h : Tri hard S X ver π F C ε n (Comp.ask q) (Comp.ask q') Φ) :
    PTri hard S X ver π F C ε n (Pw.call q) (Pw.call q') Φ := ⟨h.map fun _ _ e => e⟩
theorem need (e) {o : Option α} {o' : Option β} (h : Option.Rel Φ o o') : PTri hard S X ver π F C 0 0 (need e o) (need e o') Φ := by
  cases h with
  | some h => exact pure' h
  | none => exact throw' e

/-- Inputs of two passwords. -/
theorem input (w w') : PTri hard S X ver π F C 0 0 (input w) (input w') fun x x' => x.length = num(digestBytes) ∧ x'.length = num(digestBytes) := by
  refine (call (q := .block _) (q' := .block _) (Φ := fun _ _ => True) ?_).map fun _ _ _ =>
    ⟨first_length (by decide) _, first_length (by decide) _⟩
  rintro m ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ t L L' hs hL _
  simp only [Comp.sim_ask, tcall, Ctx.run, blk, alone, hon, Comp.subst_ask, Comp.run_map, Comp.run_ask, prodH,
    C.fixed, PMF.pure_map]
  exact .pure ⟨trivial, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.log _ _⟩, rfl, hL⟩

theorem rand (hs : F.sec = false) (k) : PTri hard S X ver π F C 0 0 (rand k) (rand k) fun a b => a = b ∧ a.length = k :=
  call (q := .rand k) (q' := .rand k) (.of_bis fun _ _ => call_bis _ (by simp) (by simp [hs]))

theorem ask (sh k t) {x x' : Bytes} (hx : x.length = x'.length) :
    PTri hard S X ver π F C 0 0 (ask sh k t x) (ask sh k t x') fun r r' => r = r' ∧ r.2.1.isLeft := by
  refine (same (.need ..)).zb ?_
  rintro _ _ ⟨rfl, -⟩
  refine (call (q := .oprf (.blind k.2 t x)) (q' := .oprf (.blind k.2 t x'))
    (Φ := fun o o' => o = o' ∧ ∀ r ∈ o, r.2.isLeft) (.of_bis fun _ _ => blind_bis _ _ hx)).zb ?_
  rintro o _ ⟨rfl, e⟩
  refine (same (.need ..)).zb ?_
  rintro r _ ⟨rfl, e'⟩
  exact (same (.check ..)).zb fun _ _ _ => pure' ⟨rfl, e r e'⟩

theorem finalize (ps : List (Pending St')) (h : ∀ p ∈ ps, p.1.isLeft) (b) :
    PTri hard S X ver π F C 0 0 (finalize ps b) (finalize ps b) Eq := by
  induction ps generalizing b with
  | nil => exact pure' rfl
  | cons p ps ih =>
    obtain ⟨j | _, k⟩ := p
    · exact (same (.check ..)).zb fun _ _ _ =>
        (call (q := .oprf (.finalize ..)) (q' := .oprf (.finalize ..)) (.of_bis fun _ _ => fin_bis _ _)).zb
          fun o _ e => e ▸ (same (.need ..)).zb fun r _ e => e.1 ▸
            (ih (fun p e => h p (.tail _ e)) _).zb fun _ _ e => e ▸ pure' rfl
    · exact absurd (h _ (.head _)) (by simp)

theorem agree (ps : List (Pending St')) (h : ∀ p ∈ ps, p.1.isLeft) (b) :
    PTri hard S X ver π F C 0 0 (agree ps b) (agree ps b) Eq :=
  (finalize ps h b).zb fun _ _ e => e ▸ (same (P := fun _ => True)
    ((SpP.need ..).zb fun _ _ => (SpP.check ..).zb fun _ _ => .pure' trivial)).mono fun _ _ e => e.1

theorem run_sym (q : Sym) (e) (s) : (sym (K := ℕ) (SK := ℕ) q >>= Pw.need e).run.sim (tcall ef ob blank hard S X ver π true) s =
    (fun o => (o.1.elim (.error e) .ok, o.2)) <$> (tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inr q) [])) s := by
  simp only [sym, Pw.call, ExceptT.run_bind, ExceptT.run_lift, Comp.sim_bind, Comp.sim_ask,
    map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext o; rcases o with ⟨_ | _, _⟩ <;> rfl

theorem cell_at {nm : Nm} {z : Z} {δ l s s' t L L'} (hs : RT π F s s') (hL : RL' F δ l L L')
    (hl : z.1 = false → z.2.headD [] ∈ l) :
    Lift (fun o o' => ER (fun r r' => ∃ a a', r = first 136 a ∧ r' = first 136 a' ∧ (z.1 = true → a' = a) ∧
        (z.1 = false → first 32 a' = xor (δ (z.2.headD [])) (first 32 a))) o.1.1 o'.1.1 ∧
        RT π F o.1.2 o'.1.2 ∧ o.2.1 = o'.2.1 ∧ RL' F δ l o.2.2 o'.2.2) 0
      (C.run ((cell nm z).run.sim (tcall ef ob blank hard S X ver π true) s) t L)
      (C.run ((cell nm z).run.sim (tcall ef ob blank hard S X ver π true) s') t L') := by
  obtain ⟨k, u, f, a⟩ := s
  obtain ⟨_, _, f', a'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ := hs
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  have hs : RT (X := X) π F (k, u, f, a) (k, u, { f with sessions := ss }, { a with x := F.x', hlog := hl' }) := ⟨rfl, rfl, h⟩
  rw [cell, run_sym, run_sym]
  simp only [tcall]
  rw [show Uc.Fn.owner { f with sessions := ss } nm.1 = f.owner nm.1 from rfl]
  cases f.owner nm.1 with
  | none => exact .pure ⟨rfl, hs, rfl, hL⟩
  | some i =>
    dsimp only
    by_cases c : a.spent = true ∨ (i, nm.2.1) ∉ a.used
    · rw [if_pos c, if_pos c]; exact .pure ⟨rfl, hs, rfl, hL⟩
    rw [if_neg c, if_neg c]
    simp only [Ctx.run, Comp.run_map, Model.call, Comp.run_ask, prodH, cellH, PMF.map_comp]
    obtain ⟨e, he⟩ : ∃ e : Equiv.Perm Block, ∀ b, (z.1 = true → e b = b) ∧
        (z.1 = false → first 32 (e b) = xor (δ (z.2.headD [])) (first 32 b)) := by
      cases hz : z.1
      · obtain ⟨e, he⟩ := exists_xorPerm (m := δ (z.2.headD [])) (by rw [hL.len]; decide)
        exact ⟨e, fun b => ⟨by simp, fun _ => by simpa [hL.len] using he b⟩⟩
      · exact ⟨1, fun b => ⟨fun _ => rfl, by simp⟩⟩
    have hz : Option.Rel (fun a a' => (z.1 = true → a' = a) ∧ (z.1 = false → first 32 a' = xor (δ (z.2.headD [])) (first 32 a)))
        (L.get (.inl ((i, nm), z))) (L'.get (.inl ((i, nm), z))) := by
      obtain ⟨_ | _, fs⟩ := z
      · exact rel_imp (hL.pad ..) fun _ _ e => ⟨by simp, fun _ => e.1⟩
      · rw [hL.tag]; cases L.get (.inl ((i, nm), true, fs)); exacts [.none, .some ⟨fun _ => rfl, by simp⟩]
    rcases e1 : L.get (.inl ((i, nm), z)) with _ | b <;> rcases e2 : L'.get (.inl ((i, nm), z)) with _ | b' <;>
      rw [e1, e2] at hz <;> cases hz
    · rw [ro_of_none _ e1, ro_of_none _ e2, PMF.map_comp, PMF.map_comp]
      conv_rhs => rw [unif, ← Sample.uniform_map_equiv e, PMF.map_comp]
      exact .of_map _ _ _ fun b _ => ⟨⟨b, e b, rfl, rfl, he b⟩, hs, rfl,
        hL.cons _ _ _ _ (he b).1 fun c => ⟨(he b).2 c, hl c⟩⟩
    · rw [ro_of_some _ e1, ro_of_some _ e2, PMF.pure_map, PMF.pure_map]
      exact .pure ⟨⟨b, b', rfl, rfl, ‹_›⟩, hs, rfl, hL⟩

theorem cell_tag (nm fs) : PTri hard S X ver π F C 0 0 (cell nm (true, fs)) (cell nm (true, fs)) Eq :=
  ⟨fun _ _ _ _ _ _ hs ⟨δ, l, hm, hL⟩ _ => (cell_at hs hL (by simp)).mono (by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ ⟨e, a, b, c⟩ <;> refine ⟨?_, a, b, δ, l, hm, c⟩ <;> try exact e
    obtain ⟨_, _, rfl, rfl, e, -⟩ := e
    rw [e rfl]; rfl) le_rfl⟩
theorem cell_pad (nm fs) : PTri hard S X ver π F C 0 1 (cell nm (false, fs)) (cell nm (false, fs))
    fun r r' => r.length = 136 ∧ r'.length = 136 :=
  ⟨fun _ _ _ _ _ _ hs ⟨δ, l, hm, hL⟩ _ => (cell_at hs (hL.more (fs.headD [])) fun _ => .head _).mono (by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ ⟨e, a, b, c⟩ <;> refine ⟨?_, a, b, δ, _, by simpa, c⟩ <;> try exact e
    obtain ⟨_, _, rfl, rfl, -⟩ := e
    exact ⟨first_length le_rfl _, first_length le_rfl _⟩) le_rfl⟩

theorem xor_first {k : Bytes} (h : k.length = 32) (b : Block) : xor k (first 136 b) = xor k (first 32 b) := by
  rw [xor, xor, List.zipWith_eq_zipWith_take_min, List.zipWith_eq_zipWith_take_min (l₂ := first 32 b)]
  simp [first, h, List.take_take]

theorem pr_mem (l : List Bytes) : Pr (PMF.uniformOfFintype Block) (first 32 · ∈ l) ≤ l.length * (1 / 2 ^ 256) := by
  induction l with
  | nil => exact (pr_eq_zero (by simp)).le.trans zero_le
  | cons a l ih =>
    refine (Privacy.Pr_mono _ (F := fun b => first 32 b = a ∨ first 32 b ∈ l) fun n _ c => List.mem_cons.1 c).trans
      ((Privacy.Pr_or ..).trans ((add_le_add (pr_first (by decide) _) ih).trans_eq ?_))
    simp [add_mul, add_comm]

theorem nonce_at (he : F.exact) {i : ℕ} {kref κ m s s' t L L'} (hk : F.ks[i]? = some κ) (hκ : κ.length = 32)
    (hs : RT π F s s') (hL : RL F m L L') (hm : m ≤ C.Q) :
    Lift (fun o o' => RT π F o.1.2 o'.1.2 ∧ o.2.1 = o'.2.1 ∧ ∃ δ l, l.length ≤ m + 1 ∧ RL' F δ l o.2.2 o'.2.2 ∧
        ER (fun n n' => n = n' ∧ n ∈ l ∧ δ n = κ) o.1.1 o'.1.1) (C.Q / 2 ^ 256)
      (C.run ((sym (.nonce i kref) >>= Pw.need .malformed).run.sim (tcall ef ob blank hard S X ver π true) s) t L)
      (C.run ((sym (.nonce i kref) >>= Pw.need .malformed).run.sim (tcall ef ob blank hard S X ver π true) s') t L') := by
  obtain ⟨δ, l, hl, hL⟩ := hL
  obtain ⟨k, u, f, a⟩ := s
  obtain ⟨_, _, f', a'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ := hs
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  have hs : RT (X := X) π F (k, u, f, a) (k, u, { f with sessions := ss }, { a with x := F.x', hlog := hl' }) := ⟨rfl, rfl, h⟩
  have hx : a.idx = F.idx := h.2.idx.exact he
  rw [run_sym, run_sym]
  simp only [tcall]
  rw [show Uc.Fn.owner { f with sessions := ss } kref = f.owner kref from rfl]
  rcases e : a.idx[i]? with _ | ⟨y, c⟩
  · exact .pure ⟨hs, rfl, δ, l, by omega, hL, rfl⟩ _
  cases f.owner kref with
  | none => exact .pure ⟨hs, rfl, δ, l, by omega, hL, rfl⟩ _
  | some j =>
    dsimp only
    split_ifs
    swap
    · exact .pure ⟨hs, rfl, δ, l, by omega, hL, rfl⟩ _
    simp only [Ctx.run, Comp.run_map, Model.call, Comp.run_ask, prodH, cellH, PMF.map_comp]
    have e2 := hL.non c
    rcases e1 : L.get (.inr c) with _ | b <;> rw [e1] at e2
    · rw [ro_of_none _ e1, ro_of_none _ e2, PMF.map_comp, PMF.map_comp]
      refine .of_coupling _ _ _ ((Privacy.Pr_mono _ (F := (first 32 · ∈ l)) fun b _ hb => by_contra fun hn => hb
        ⟨hs, rfl, _, _, by simpa, hL.nonce (hx ▸ e) hk hκ b hn, rfl, .head _, by simp⟩).trans ((pr_mem l).trans ?_))
      rw [mul_one_div]; gcongr; exact_mod_cast hl.trans hm
    · rw [ro_of_some _ e1, ro_of_some _ e2, PMF.pure_map, PMF.pure_map]
      obtain ⟨hb, i', y', e3, e4⟩ := hL.key c b e1
      obtain rfl : i' = i := by
        have nd := h.2.idx.nodup
        rw [← hx] at e3
        dsimp only at nd
        have a1 := List.getElem?_eq_some_iff.1 e3
        have a2 := List.getElem?_eq_some_iff.1 e
        obtain ⟨b1, a1⟩ := a1
        obtain ⟨b2, a2⟩ := a2
        exact (List.Nodup.getElem_inj_iff nd (hi := by simpa) (hj := by simpa)).1 (by simp [a1, a2])
      exact .pure ⟨hs, rfl, δ, l, by omega, hL, rfl, hb, Option.some.inj (e4.symm.trans hk)⟩ _

/-- Under the nonce of a record two data keys have the same ciphertext, except with probability `C.Q / 2^256`
and for one new pad. -/
theorem fresh (he : F.exact) (i : ℕ) (kref nm) {k k' : Bytes} (hk : k.length = 32) (hk' : k'.length = 32)
    (hi : F.ks[i]? = some (xor k k')) {f : Bytes → Party ℕ St' ℕ γ}
    {f' : Bytes → Party ℕ St' ℕ δ} (h : ∀ head, PTri hard S X ver π F C 0 0 (f head) (f' head) Ψ) :
    PTri hard S X ver π F C (C.Q / 2 ^ 256) 1
      ((sym (.nonce i kref) >>= Pw.need .malformed) >>= fun n => cell nm (false, [n, le64 0]) >>= fun r => f (n ++ xor k r))
      ((sym (.nonce i kref) >>= Pw.need .malformed) >>= fun n => cell nm (false, [n, le64 0]) >>= fun r => f' (n ++ xor k' r)) Ψ := by
  refine ⟨fun m s s' t L L' hs hL hm => ?_⟩
  rw [← add_zero (_ / _), ExceptT.run_bind, ExceptT.run_bind (x := _ >>= Pw.need _)]
  simp only [Ctx.run, Comp.sim_bind, Comp.run_bind]
  refine (nonce_at he hi (by simp [xor_length, hk, hk']) hs hL (by omega)).bind ?_
  rintro ⟨⟨n | n, u⟩, t, K⟩ - ⟨⟨n' | n', u'⟩, _, K'⟩ - ⟨hu, ⟨⟩, δ, l, hl, hK, e⟩
  · exact .pure ⟨e, hu, rfl, δ, l, hl, hK⟩
  · exact e.elim
  · exact e.elim
  obtain ⟨rfl, hn, hδ⟩ := e
  simp only [ExceptT.run_bind, Comp.sim_bind, Comp.run_bind]
  rw [← add_zero 0]
  refine (cell_at (z := (false, [n, le64 0])) hu hK fun _ => hn).bind ?_
  rintro ⟨⟨r | r, u⟩, t, K⟩ - ⟨⟨r' | r', u'⟩, _, K'⟩ - ⟨e, hu, ⟨⟩, hK⟩
  · exact .pure ⟨e, hu, rfl, δ, l, hl, hK⟩
  · exact e.elim
  · exact e.elim
  obtain ⟨a, a', rfl, rfl, -, e⟩ := e
  have : xor k (first 136 a) = xor k' (first 136 a') := by
    rw [xor_first hk, xor_first hk', e rfl]
    simp only [List.headD_cons, hδ]
    have hf := first_length (show 32 ≤ 136 by decide) a
    generalize first 32 a = r at hf
    refine List.ext_getElem (by simp [xor, hk, hk', hf]) fun i _ _ => ?_
    simp only [xor, List.getElem_zipWith]
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (k'[i]'_), BitVec.xor_assoc (k[i]'_), BitVec.xor_self, BitVec.xor_zero]
  dsimp only; rw [this]
  exact (h _).run _ _ _ _ _ _ hu ⟨δ, l, hl, hK⟩ (by simpa)
end PTri

end Sylvanite.Pw.Raid
