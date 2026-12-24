import Sylvanite.Proof.Math.Passwords.RaidCost
import Sylvanite.Proof.Math.Passwords.HardenStrayTr
/-! What a call of the raid does to the functionality and the logs, under fixed functions. -/
namespace Sylvanite
namespace Comp.Along
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ τ : Type} {Tr : ∀ q, σ → R q → σ → Prop}
  {Φ : α → σ → Prop} {c : Comp Q R α}

/-- The handler follows `Tr` until it escapes, and then stays outside. -/
theorem esc {fit : ∀ q, R' q → Prop} {h : ∀ q, τ → Comp Q' R' (R q × τ)} (π : τ → σ) (out : τ → Prop)
    (hh : ∀ q t, SP (fun _ => 0) fit (fun o => (Tr q (π t) o.1 (π o.2) ∨ out o.2) ∧ (out t → out o.2)) (h q t) 0) {t}
    (hc : Along Tr Φ c (π t) ∨ out t) : SP (fun _ => 0) fit (fun o => Φ o.1 (π o.2) ∨ out o.2) (c.sim h t) 0 := by
  induction c generalizing t with
  | pure a => exact hc
  | query q k ih =>
    exact (hh q t).bind fun o e => ih _ (hc.elim (fun hc => e.1.imp_left (hc _ _)) fun x => .inr (e.2 x))
  | sample p k ih => exact fun b e => ih b (hc.imp_left (· b e))
end Comp.Along

namespace Pw.Raid.Clash
open Final Final.Uc Final.Model Sylvanite.Comp Harden.Stray
open Harden (Par)
variable [Channel]

structure V where
  (keys held : List (Option Bytes))
  sessions : List (Option Session)
  answers : List (Triple × Bytes)

def V.of (f : Uc.Fn) : V := ⟨f.keys, f.held, f.sessions, f.answers⟩

variable (L : Bytes → Prop) (f : Bytes → Block) (F : ℕ → Bytes → Bytes → Bytes) (hard : Stretch → Bytes → Bytes → Bytes)
  (ver : Bool)

/-- Session `j` is open and its key's server gave `resp`. -/
def V.Served (s : V) (j : ℕ) (resp : Bytes) (i : ℕ) (z : Session) : Prop :=
  s.sessions[j]?.join = some z ∧ z.isOpen ∧ s.keys.idxOf? (some z.ref) = some i ∧ ((i, z.tag, z.req), resp) ∈ s.answers

/-- Only the sessions in `J` may have changed. -/
structure Frame (J : ℕ → Prop) (s t : V) : Prop where
  keys : t.keys = s.keys
  held : t.held = s.held
  answers : t.answers = s.answers
  length : t.sessions.length = s.sessions.length
  same : ∀ k, ¬ J k → t.sessions[k]? = s.sessions[k]?

/-- Calls on the paths whose hashes lie in `L`. -/
def Tr : ∀ q : Pw.Call ℕ St' ℕ, V → q.Ans → V → Prop
  | .block b, s, r, t => (r = f b ∧ t = s) ∧ L b
  | .rand n, s, r, t => r.length = n ∧ t = s
  | .hard c a y, s, r, t => r = hard c a y ∧ t = s
  | .oprf .gen, s, r, t => t = { s with keys := s.keys ++ [r.map (·.2.2)] } ∧
      ∀ k ∈ r, k.1 = s.keys.length ∧ some k.2.2 ∉ s.keys
  | .oprf (.corrupt _), s, _, t => t = s
  | .oprf (.evaluate i tag req), s, r, t =>
      t = { s with answers := r.toList.map ((i, tag, req), ·) ++ s.answers }
  | .oprf (.validate _ kref), s, r, t => t = { s with held := s.held ++ [r.map fun _ => kref] } ∧
      ∀ k ∈ r, k = s.held.length
  | .oprf (.blind k tag x), s, r, t => ∃ o, t = { s with sessions := s.sessions ++ [o] } ∧
      ∀ a ∈ r, a.2 = .inl s.sessions.length ∧ ∃ ref, s.held[k]?.join = some ref ∧ o = some ⟨ref, tag, a.1, [x], true⟩
  | .oprf (.finalize (.inl j) resp), s, r, t => Frame (· = j) s t ∧
      (∀ i z x, s.Served j resp i z → z.inputs = [x] → r = some (F i z.tag x)) ∧
      (ver → ∀ i z x y, s.sessions[j]?.join = some z → s.keys.idxOf? (some z.ref) = some i → z.inputs = [x] →
        r = some y → y = F i z.tag x)
  | .oprf (.finalize (.inr _) _), s, _, t => t = s

theorem tr_local : Local f hard (Tr L f F hard ver) := ⟨fun _ _ _ _ e => e.1, fun _ _ _ _ e => e, fun _ _ _ _ _ _ e => e⟩

theorem settle_ver {pre} {ver : Bool} {f g : Uc.Fn} {z r v is i x} (hv : ver) (e : f.settle pre ver z r v = some (is, g))
    (hi : f.keys.idxOf? (some z.ref) = some i) (hx : z.inputs = [x]) : is = [.own i] := by
  have ho : f.owner z.ref = some i := hi
  simp only [Fn.settle, Option.bind_eq_bind, hv, hx, ho] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, c, e⟩ := e
    obtain ⟨l, a⟩ : ls.length = 1 ∧ ∀ y ∈ ls, y = none := by simpa [guard] using c
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
    cases a y (.head _)
    obtain ⟨_, -, e⟩ := e
    cases e; simp [Fn.index, ho]

theorem settle_view {pre ver} {f g : Uc.Fn} {z r v is} (e : f.settle pre ver z r v = some (is, g)) :
    V.of g = V.of f := by
  simp only [Fn.settle, Option.bind_eq_bind] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, -, e⟩ := e
    split at e
    · split_ifs at e
      · cases e; rfl
      · obtain ⟨g₁, n, e⟩ := Option.bind_eq_some_iff.1 e
        cases e
        unfold Uc.Fn.spend at n; split_ifs at n <;> cases n <;> rfl
    · cases e; rfl

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {Leak α : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (π : Par) (ω : Fns O fun _ : ℕ => Block)

variable (ef blank) in
/-- Queries to the oracle are answered by `ω`. -/
def fitω : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ, SumR (SumR (ef.model blank).RE (RX O)) EnvR q → Prop
  | .inl (.inr x), r => r = ω (.inl x)
  | _, _ => True

abbrev Sω {β} (P : β → Prop) (c : MA ef blank β) : Prop := SP (fun _ => 0) (fitω ef blank ω) P c 0

theorem Sω.sound {β} {P : β → Prop} {c : MA ef blank β} (h : Sω ω P c) :
    ∀ o ∈ (ef.ev blank ω (via (realEnv ef ob blank hard) c)).support, P o := by
  intro o ho
  simp only [Effect.ev, via, run_subst, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  refine h.run_fit _ ?_ _ o ho
  rintro ((e | x) | g) t o ho
  · trivial
  · change o ∈ PMF.support (PMF.bind (PMF.pure (ω (.inl x), t)) fun o => PMF.pure o) at ho
    simp at ho
    rw [ho]; rfl
  · trivial

theorem ask_ω (x) : Sω ω (· = ω (.inl x)) (alone (hon (Comp.ask (R := RX O) x)) : MA ef blank _) :=
  ⟨le_rfl, fun _ e => e⟩

/-- The simulator keeps the functionality's lists and the parties' logs. -/
def Same (s t : Uc.Fn × Aux) : Prop := V.of t.1 = V.of s.1 ∧ t.2.hlog = s.2.hlog ∧ t.2.plog = s.2.plog

theorem simA_view (stop q t s) : Sω ω (fun o => Same s o.2.2) (simA ef ob blank X π stop q t s) := by
  refine (SP.sim (fit := fun _ _ => True) (Same s) ?_
    (.of_cost (Cost.zero (X.step q t))) ⟨rfl, rfl, rfl⟩).map (fun _ e => e.2) le_rfl
  have ro : ∀ t g u, Same s (g, u) → Sω ω (fun o => Same s o.2) (readOwn ef blank π stop t g u) :=
    fun t g u e => .ite (fun _ => e) fun _ => (ask_ω ω _).map (fun _ _ => e) le_rfl
  rintro ((e | x | p) | t) u hu
  · exact SP.map (P := fun _ => True) (m := 0) ⟨le_rfl, fun _ _ => trivial⟩ (fun _ _ => ⟨trivial, hu⟩) le_rfl
  · exact (ask_ω ω _).map (fun _ _ => ⟨trivial, hu⟩) le_rfl
  · refine .ite (fun _ => ⟨trivial, hu⟩) fun _ => ?_
    rcases p with ⟨_ | _, _⟩
    · exact (ro _ _ _ hu).mono fun _ e => ⟨trivial, e⟩
    · exact (ask_ω ω _).map (fun _ _ => ⟨trivial, hu⟩) le_rfl
  · simp only [acc]
    split
    · rename_i g e
      refine (ro _ _ _ ?_).map (fun _ e' => ⟨trivial, e'⟩) le_rfl
      unfold Uc.Fn.spend at e
      split_ifs at e <;> cases e <;> exact hu
    · exact ⟨trivial, hu⟩

def fω (b : Bytes) : Block := ω (.inl (.inl (domain ++ b)))
def Fω (ob : O → Bytes) (i : ℕ) (t x : Bytes) : Bytes := ob (ω (.inl (.inr (.own i, t, x))))

/-- The logs hold the values of `ω`. -/
def Logged (ob : O → Bytes) (a : Aux) : Prop :=
  (∀ u ∈ a.hlog, u.2 = ω (.inl (.inl u.1))) ∧ ∀ u ∈ a.plog, u.2 = ob (ω (.inl (.inr u.1)))

/-- A hash outside `L` was logged. -/
def Out (a : Aux) : Prop := ∃ b r, (domain ++ b, r) ∈ a.hlog ∧ ¬ L b

theorem tcall_tr (q : Pw.Call ℕ St' ℕ) (s : TS ef ob blank X) :
    Sω ω (fun o => (Tr L (fω ω) (Fω ω ob) hard ver q (V.of s.2.2.1) o.1 (V.of o.2.2.2.1) ∨ Out L o.2.2.2.2) ∧
        s.2.2.2.hlog ⊆ o.2.2.2.2.hlog ∧ (Logged ω ob s.2.2.2 → Logged ω ob o.2.2.2.2))
      (tcall ef ob blank hard S X ver π false q s) := by
  obtain ⟨l, t, g, u⟩ := s
  have sm := simA_view X π ω false
  have lg : ∀ {a : Aux}, a.hlog = u.hlog ∧ a.plog = u.plog → u.hlog ⊆ a.hlog ∧ (Logged ω ob u → Logged ω ob a) :=
    fun e => ⟨e.1 ▸ List.Subset.refl _, fun h => ⟨e.1 ▸ h.1, e.2 ▸ h.2⟩⟩
  have l₀ := lg (a := u) ⟨rfl, rfl⟩
  rcases q with b | _ | _ | _ | _ | _ | _ | _ | ⟨j | (⟨nm, z⟩ | y | ⟨i, x, y⟩ | ⟨i, k⟩), r⟩ <;> simp only [tcall]
  · refine (ask_ω ω _).map (fun r e => ⟨?_, List.subset_cons_self .., fun h =>
      ⟨List.forall_mem_cons.2 ⟨e, h.1⟩, h.2⟩⟩) le_rfl
    by_cases hb : L b
    exacts [.inl ⟨⟨e, rfl⟩, hb⟩, .inr ⟨b, r, .head _, hb⟩]
  · exact .ite (fun e => SP.map (P := fun _ => True) (m := 0) ⟨le_rfl, fun _ _ => trivial⟩
      (fun _ _ => ⟨.inl ⟨first_length e.2 _, rfl⟩, l₀⟩) le_rfl)
      fun _ => (SP.coin _).map fun _ e => ⟨.inl ⟨length_bytes e, rfl⟩, l₀⟩
  · exact ⟨.inl ⟨rfl, rfl⟩, l₀⟩
  · refine (sm ..).bind fun o e => SP.pure' ⟨.inl ?_, lg e.2⟩
    replace e := e.1
    simp only [V.of, V.mk.injEq] at e
    simp only [Tr, V.of, e, Option.map_map]
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 hk
    have := (Option.filter_eq_some_iff.1 hk').2
    simp only [decide_eq_true_eq] at this
    exact ⟨rfl, this.1⟩
  · exact .ite (fun _ => ⟨.inl rfl, l₀⟩) fun _ => (sm ..).map fun _ e => ⟨.inl e.1, lg e.2⟩
  · refine .ite (fun _ => ⟨.inl rfl, l₀⟩) fun _ => (sm ..).bind fun _ e => .ite (fun _ => ⟨.inl e.1, lg e.2⟩) fun _ =>
      (sm ..).bind fun _ e' => SP.pure' ⟨.inl ?_, lg ⟨e'.2.1.trans e.2.1, e'.2.2.trans e.2.2⟩⟩
    replace e := e.1
    replace e' := e'.1
    simp only [Uc.Fn.grant] at e'
    simp only [V.of, V.mk.injEq] at e e'
    split_ifs at e' <;> simp [Tr, V.of, e, e']
  · refine (sm ..).bind fun o e => SP.pure' ⟨.inl ?_, lg e.2⟩
    replace e := e.1
    simp only [V.of, V.mk.injEq] at e
    simp only [Tr, V.of, e, Option.map_map]
    refine ⟨?_, fun k hk => ?_⟩
    · cases h : o.1.2.filter _ with
      | none => rfl
      | some r =>
        have := (Option.filter_eq_some_iff.1 h).2
        simp [Uc.Fn.wanted] at this
        simp [this.1]
    · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hk; rfl
  · split
    · exact ⟨.inl ⟨none, rfl, by simp⟩, l₀⟩
    · rename_i ref h
      refine (sm ..).bind fun o e => SP.pure' ⟨.inl ?_, lg e.2⟩
      replace e := e.1
      simp only [V.of, V.mk.injEq] at e
      refine ⟨_, by simp only [V.of, e]; rfl, fun k hk => ?_⟩
      obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 hk
      refine ⟨rfl, ref, h, ?_⟩
      rw [hk']; rfl
  · split
    · rename_i h
      exact ⟨.inl ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun i z x e => by simp [V.Served, V.of, h] at e, nofun⟩, l₀⟩
    · rename_i z h
      refine (sm ..).bind fun o e => ?_
      obtain ⟨⟨l', v⟩, t', g', u'⟩ := o
      obtain ⟨e, e₁⟩ := e
      simp only [V.of, V.mk.injEq] at e
      have fr : ∀ g'' : Uc.Fn, V.of g'' = V.of { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } →
          Frame (· = j) (V.of g) (V.of g'') := fun _ x => by
        rw [x]
        exact ⟨e.1, e.2.1, e.2.2.2, by simp [V.of, e], fun k hk => by
          simp only [V.of, e]; exact List.getElem?_set_ne (Ne.symm hk)⟩
      have sv : ∀ i y, (V.of g).Served j r i y → y = z ∧ z.isOpen = true ∧ Uc.Fn.settle S.reqId
          { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } ver z r v =
          some (z.inputs.map fun _ => .own i, { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) }) :=
        fun i y hy => by
          cases hy.1.symm.trans h
          exact ⟨rfl, hy.2.1, settle_served S.reqId ver (e.1 ▸ hy.2.2.1) (e.2.2.2 ▸ hy.2.2.2)⟩
      dsimp only
      split
      · rename_i n
        exact ⟨.inl ⟨fr _ rfl, fun i y x hy _ => by obtain ⟨-, o, st⟩ := sv i y hy; simp [o, st] at n, nofun⟩, lg e₁⟩
      · rename_i is g'' n
        simp only [Bool.false_eq_true, if_false]
        have vg : V.of g'' = V.of { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } := by
          split_ifs at n
          exact settle_view n
        refine SP.map (P := fun ys => ys = (is.zip z.inputs).map fun p =>
          ((p.1, z.tag, p.2), ob (ω (.inl (.inr (p.1, z.tag, p.2)))))) (m := 0) ?_
          (fun ys hy => ⟨.inl ⟨fr _ vg, fun i y x hs hx => ?_, fun hv i y x w hs hi hx hw => ?_⟩, (lg e₁).1, fun h => ⟨e₁.1 ▸ h.1, fun u m => ?_⟩⟩) le_rfl
        · generalize is.zip z.inputs = ps
          induction ps with
          | nil => exact SP.pure' rfl
          | cons p ps ih =>
            rw [List.mapM_cons]
            exact SP.bind (m := 0) (P := (· = ((p.1, z.tag, p.2), ob (ω (.inl (.inr (p.1, z.tag, p.2)))))))
              ((ask_ω ω _).map (fun _ e => by rw [e]) le_rfl) fun _ e => ih.bind fun _ e' => SP.pure' (by rw [e, e']; rfl)
        · obtain ⟨rfl, o, st⟩ := sv i y hs
          simp only [o, if_true, st, Option.some.injEq, Prod.mk.injEq] at n
          rw [hy, ← n.1, hx]; rfl
        · cases hs.symm.trans h
          split_ifs at n
          rw [hy, settle_ver hv n (i := i) (by rw [show _ = g.keys from e.1]; exact hi) hx, hx] at hw
          cases hw; rfl
        · refine (List.mem_append.1 m).elim (fun m => ?_) fun m => h.2 u (e₁.2 ▸ m)
          rw [hy] at m; obtain ⟨p, -, rfl⟩ := List.mem_map.1 m; rfl
  · split
    · exact .ite (fun _ => ⟨.inl rfl, l₀⟩) fun _ =>
        SP.map (P := fun _ => True) (m := 0) ⟨le_rfl, fun _ _ => trivial⟩ (fun _ _ => ⟨.inl rfl, l₀⟩) le_rfl
    · exact ⟨.inl rfl, l₀⟩
  · exact ⟨.inl rfl, l₀⟩
  · exact ⟨.inl rfl, l₀⟩
  · split
    · exact .ite (fun _ => SP.map (P := fun _ => True) (m := 0) ⟨le_rfl, fun _ _ => trivial⟩
        (fun _ _ => ⟨.inl rfl, l₀⟩) le_rfl) fun _ => ⟨.inl rfl, l₀⟩
    · exact ⟨.inl rfl, l₀⟩

end Pw.Raid.Clash
end Sylvanite
