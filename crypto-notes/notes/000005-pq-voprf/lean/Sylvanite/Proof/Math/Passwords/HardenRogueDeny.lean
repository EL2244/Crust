import Sylvanite.Proof.Math.Passwords.HardenRogueInv
import Sylvanite.Proof.Math.Passwords.LinHarden
import Sylvanite.Proof.Math.Passwords.BridgeCost
import Sylvanite.Proof.Math.Passwords.Meter
/-! In a verifiable suite the right password is not called wrong. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Sylvanite.Comp
variable {Leak O : Type} (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}
  {W : Uc.World Bytes H O} (X : Uc.Simulator M W Leak) (shape : Bytes → Option Shape)
  (ω : ∀ q : Bytes ⊕ Uc.Point, SumR H (fun _ => O) q)

/-- The contract of the ideal world: hashes come from `ω`, and an output is the value at a point. Without honest keys a
reference names one function. -/
def ideal : Contract ℕ ℕ (HS X) where
  f s := ω (.inl (domain ++ s))
  hard := hard
  seen _ _ := True
  key w k r := w.2.2.held[k]? = some (some r)
  st w j r t x := ∃ s, w.2.2.sessions[j]? = some (some s) ∧ s.ref = r ∧ s.tag = t ∧ s.inputs = [x]
  out r t x y := ∃ i : Uc.Index, i = .other r none ∧ y = W.bytes (ω (.inr (i, t, x)))

def fitW : ∀ q : W.M.E ⊕ (Bytes ⊕ Uc.Point), SumR W.M.RE (SumR H fun _ => O) q → Prop
  | .inl _, _ => True
  | .inr s, r => r = ω s

theorem sim_keeps (q s) : SP (fun _ => 0) (fitW ω) (fun a => a.2.2.keys = s.2.keys ∧ a.2.2.held = s.2.held ∧
    a.2.2.sessions = s.2.sessions) (Uc.sim X q s) 0 :=
  (SP.of_bis (sim_lists X q s)).mono fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩

variable {S hard X ω} in
theorem le_of {w w' : HS X} (hh : w.2.2.held <+: w'.2.2.held) (hs : ∀ (j : ℕ) (s : Uc.Session), w.2.2.sessions[j]? = some (some s) →
    ∃ o, w'.2.2.sessions[j]? = some (some { s with isOpen := o })) : (ideal hard X ω).Le w w' :=
  ⟨fun _ => id, fun k r e => by
    obtain ⟨t, ht⟩ := hh
    have e : w.2.2.held[k]? = some (some r) := e
    show w'.2.2.held[k]? = _
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e],
    fun j _ _ _ ⟨s, e, h⟩ => (hs j s e).elim fun _ e' => ⟨_, e', h⟩⟩

theorem hcall_gives (q) (hq : client q) (w : HS X) (hw : w.2.2.keys = []) : SP (fun _ => 0) (fitW ω)
    (fun o => (ideal hard X ω).Le w o.2 ∧ (ideal hard X ω).Gives q w o.1 o.2 ∧ o.2.2.2.keys = [])
    (hcall hard S X true q w) 0 := by
  obtain ⟨l, t, f⟩ := w
  have R := Contract.Le.refl (ideal hard X ω) (l, t, f)
  rcases q with b | n | _ | _ | _ | _ | ⟨pk, kref⟩ | ⟨k, tg, x⟩ | ⟨j, r⟩ <;> try exact hq.elim
  · exact ⟨le_rfl, fun _ e => ⟨R, ⟨e, trivial⟩, hw⟩⟩
  · exact SP.map (SP.coin _) fun _ e => ⟨R, length_bytes e, hw⟩
  · exact ⟨R, rfl, hw⟩
  · simp only [hcall, fcall, Uc.functionality, map_bind]
    refine (sim_keeps X ω _ _).bind fun ⟨⟨_, r⟩, _, g⟩ ⟨a, b, c⟩ => ⟨le_of (by simp_all) fun j s e => ⟨s.isOpen, c ▸ e⟩, ?_, a.trans hw⟩
    intro k hk
    dsimp only at a b c hk
    simp only [Option.mem_def, Option.map_eq_some_iff] at hk
    obtain ⟨r', e, rfl⟩ := hk
    have := (Option.filter_eq_some_iff.1 e).2
    simp only [Uc.Fn.wanted, Option.toList_some, List.cons_append, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at this
    show (g.held ++ [_])[f.held.length]? = _
    rw [e, b, this.1]; simp
  · simp only [hcall, fcall, Uc.functionality]
    have grow : ∀ (g : Uc.Fn) o l' t', g.held = f.held → g.sessions = f.sessions →
        (ideal hard X ω).Le (l, t, f) (l', t', { g with sessions := g.sessions ++ [o] }) := fun g o _ _ b c =>
      le_of (by simp [b]) fun j s e => ⟨s.isOpen, by
        simpa [c, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1] using e⟩
    split
    · exact ⟨grow _ _ _ _ rfl rfl, by simp [Contract.Gives], hw⟩
    · rename_i ref hr
      rw [map_bind]
      refine (sim_keeps X ω _ _).bind fun ⟨⟨_, r⟩, _, g⟩ ⟨a, b, c⟩ => ⟨grow _ _ _ _ b c, ?_, a.trans hw⟩
      intro o ho ref' hk
      dsimp only at a b c ho
      simp only [Option.mem_def, Option.map_eq_some_iff] at ho
      obtain ⟨r', e, rfl⟩ := ho
      have hk : f.held[k]? = some (some ref') := hk
      obtain rfl : ref' = ref := by simpa [hk] using hr
      exact ⟨⟨ref', tg, r', [x], true⟩, by
        show (g.sessions ++ [_])[f.sessions.length]? = _
        rw [e, c]; simp, rfl, rfl, rfl⟩
  · simp only [hcall, fcall, Uc.functionality]
    split
    · exact ⟨R, by simp [Contract.Gives], hw⟩
    rename_i s hs
    replace hs := Option.join_eq_some_iff.1 hs
    rw [if_neg (by simp), map_bind]
    refine (sim_keeps X ω _ _).bind fun ⟨⟨_, v⟩, _, g⟩ ⟨a, b, c⟩ => ?_
    dsimp only at a b c ⊢
    have shut : ∀ (g' : Uc.Fn) l' t', g'.held = g.held → g'.sessions = g.sessions.set j (some { s with isOpen := false }) →
        (ideal hard X ω).Le (l, t, f) (l', t', g') := fun g' _ _ b' c' => le_of (by simp [b', b]) fun i u e => by
      dsimp only at e ⊢
      rw [c', c]
      by_cases hj : j = i
      · subst hj
        obtain rfl : s = u := by simpa [hs] using e
        exact ⟨false, by simp [(List.getElem?_eq_some_iff.1 e).1]⟩
      · exact ⟨u.isOpen, by simpa [List.getElem?_set_ne hj] using e⟩
    split
    · exact ⟨shut _ _ _ rfl rfl, by simp [Contract.Gives], a.trans hw⟩
    rename_i is g' e
    split_ifs at e
    replace hw : f.keys = [] := hw
    simp only [Uc.Fn.settle, Uc.Fn.owner, a, hw, List.idxOf?_nil, Option.any_none, Bool.false_eq_true, if_false,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, hg, _, ⟨⟩, ⟨⟩⟩ := e
    have hg : ls.length = s.inputs.length ∧ ls.all (· = none) := by simpa [guard] using hg
    rw [Functor.map_map]
    by_cases hx : ∃ x, s.inputs = [x]
    · obtain ⟨x, hx⟩ := hx
      obtain rfl : ls = [none] := by
        obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (hx ▸ hg.1)
        simpa using hg.2
      simp only [hx, List.map, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil]
      refine ⟨le_rfl, fun _ e => ⟨shut _ _ _ rfl (by rw [hx]), ?_, rfl⟩⟩
      rintro _ ⟨⟩ ref tg x' ⟨u, eu, rfl, rfl, h⟩
      obtain rfl : s = u := by simpa [hs] using eu
      obtain rfl : x = x' := by simpa [hx] using h
      exact ⟨_, by simp [Uc.Fn.index, Uc.Fn.owner], congrArg _ e⟩
    · refine SP.map (.of_cost (Cost.zero _)) fun _ _ => ⟨shut _ _ _ rfl rfl, ?_, rfl⟩
      rintro _ - ref tg x' ⟨u, eu, -, -, h⟩
      obtain rfl : s = u := by simpa [hs] using eu
      exact absurd ⟨_, h⟩ hx

theorem denying_zero {ok} (hW : W.M.Pointwise ok) (A : Adv M Leak Rogue Rogue.Ans Unit) :
    hybrid hard S X true (denying shape) A true = 0 := by
  rw [← pr_true_eq, ← nonpos_iff_eq_zero]
  refine hW.pr_le_const fun ω _ τ e t => (pr_eq_zero fun b hb => ?_).le
  simp only [Model.run, PMF.pure_bind, PMF.mem_support_map_iff] at hb
  obtain ⟨o, ho, rfl⟩ := hb
  refine Bool.eq_false_iff.1 (SP.run (fit := fitW ω) (w := fun _ => 0) (n := 0) (P := (· = false)) ?_ ?_ t o ho)
  · refine SP.map (m := 0) (SP.sim (w := fun _ => 0) (fit := fun _ _ => True) (fun s : Shop ℕ ℕ × HS X =>
      (ideal hard X ω).Inv s.1 s.2 ∧ s.2.2.2.keys = []) ?_ (.of_cost (Cost.zero A)) ⟨Contract.inv_init, rfl⟩)
      fun o h => h.2.1.denying (by rintro _ _ _ _ _ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩; rfl)
    rintro (q | q | q) s h
    · exact SP.map (sim_keeps X ω _ _) fun o ⟨a, b, c⟩ => ⟨trivial,
        h.1.le (le_of (by simp [b]) fun j u e => ⟨u.isOpen, c ▸ e⟩), a.trans h.2⟩
    · exact SP.map (Contract.WP.sound (fun w : HS X => w.2.2.keys = []) (fun q w a => hcall_gives S hard X ω q a w)
        (Contract.step_wp shape q h.1) h.2) fun _ e => ⟨trivial, e⟩
    · exact And.intro trivial h
  · rintro (x | s) u o ho
    · trivial
    · simp at ho; rw [ho]; rfl

end Sylvanite.Pw.Harden
