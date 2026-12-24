import Frm.SumTex
import Frm.StdGen
import Frm.ArrRunSumStep
namespace Frm.Arr
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Sum
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {S : Src Pt Pb X A C} {uY : List HY} {Γ : Prg Pt Pb In Sl X O HX HY}
  {kind : Nat → Kind} {P : Pol Pt} {B : BoxPar Pt X O} {Q' : GReq Pt (Lab Sl In) X O → Prop} {γ : GReq Pt (Lab Sl In) X O → Nat}
  {c c' : Cache Pb X} {log : GLog Pt In Sl X O} {seen : List (GReq Pt (Lab Sl In) X O)} {s : S.σ} {τ : Table HX HY}
  {ps : Pt → PS Pt Pb In Sl X O} {rd : Pt × Nat → Option (Pb × X)}

/-- On the activation x, the party i in the state t reads the records, from c to c', and advances with the claims cl. -/
def Adv (S : Src Pt Pb X A C) (uY : List HY) (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (B : BoxPar Pt X O)
    (Q' : GReq Pt (Lab Sl In) X O → Prop) (γ : GReq Pt (Lab Sl In) X O → Nat) (s : S.σ) (q : Call Pt Pb In Sl O)
    (x : Sum.Act Sl In O) (cl : List (Claim X O)) (c c' : Cache Pb X) (i : Pt) (t : PS Pt Pb In Sl X O) : Prop :=
  ∀ log seen τ F, ((Sum.party Γ kind P.ok i t x).run (loH S uY B Q' γ) (lo c log seen s τ)).E F =
    ((Sum.advance Γ kind i q.a q.p q.W q.m cl).run (loH S uY B Q' γ) (lo c' log seen s τ)).E fun r =>
      F ({ t with ph := put t.ph q.a r.1 }, r.2)
/-- Only the phases of the slot a have changed. -/
def Rest (a : Sl) (ps ps' : Pt → PS Pt Pb In Sl X O) : Prop :=
  ∀ j, (ps' j).appr = (ps j).appr ∧ ∀ b, b ≠ a → (ps' j).ph b = (ps j).ph b
theorem Rest.trans {a : Sl} {p₁ p₂ p₃ : Pt → PS Pt Pb In Sl X O} (h : Rest a p₁ p₂) (k : Rest a p₂ p₃) : Rest a p₁ p₃ :=
  fun j => ⟨(k j).1.trans (h j).1, fun b n => ((k j).2 b n).trans ((h j).2 b n)⟩

variable {q : Call Pt Pb In Sl O} (hc : B.cor = P.cor) (h : ∀ q, S.hon s q = .pure (rd q, s))
include hc h
theorem E_wake {x cl o} (d : det τ (Γ.next q.a q.p q.m (vals cl)) = some o) (ok : ∀ x, Sends Γ kind q.a q.W q.m cl o x → Q' x ∧ x.Ok B) :
    ∀ (l : List Pt) (i : Pt) (c : Cache Pb X) (ps log), (i :: l).Nodup → (∀ j ∈ i :: l, j ∈ honest P.cor q.W ∧ rdAll rd j (Γ.G q.a) c' = (true, c')) →
      Adv S uY Γ kind P B Q' γ s q x cl c c' i (ps i) → (∀ j ∈ l, Adv S uY Γ kind P B Q' γ s q x cl c' c' j (ps j)) →
      ∃ ps' log', Rest q.a ps ps' ∧ (∀ j ∈ i :: l, (ps' j).ph q.a = phase q.p q.W q.m cl o) ∧ (∀ j, j ∉ i :: l → ps' j = ps j) ∧
        (∀ y, y ∈ log' ↔ y ∈ log ∨ (y.1 ∈ i :: l ∧ Sends Γ kind q.a q.W q.m cl o y.2)) ∧ ∀ F,
        ((wake x (i :: l)).run (reA S uY Γ kind P B Q' γ) (ps, lo c log seen s τ)).E F = F ((), (ps', lo c' log' seen s τ)) := by
  intro l
  induction l with
  | nil | cons k l ih =>
    intro i c ps log n m a1 a2
    have hi := mem_honest.1 (m i List.mem_cons_self).1
    obtain ⟨log₁, e1, e2⟩ := E_advance (uY := uY) (γ := γ) (log := log) (seen := seen) h d (m i List.mem_cons_self).2 ⟨hc ▸ hi.2, hi.1⟩ ok
    have r : Rest q.a ps (put ps i { ps i with ph := put (ps i).ph q.a (phase q.p q.W q.m cl o) }) := fun j => by
      by_cases e : j = i
      · rw [e, put_self]; exact ⟨rfl, fun b nb => put_ne _ _ nb⟩
      · rw [put_ne _ _ e]; exact ⟨rfl, fun _ _ => rfl⟩
    first
    | refine ⟨_, log₁, r, fun j mj => ?_, fun j nj => put_ne _ _ fun e => nj (e ▸ List.mem_cons_self), fun y => ?_, fun F => ?_⟩
      · rw [List.mem_singleton.1 mj, put_self]; exact put_self _ _ _
      · rw [e1, List.mem_singleton]
      · rw [wake, E_ask, re_act hi.2, a1, e2]; exact E_ret _ _ _ _
    | have ni := (List.nodup_cons.1 n).1
      have same : ∀ j ∈ k :: l, put ps i { ps i with ph := put (ps i).ph q.a (phase q.p q.W q.m cl o) } j = ps j :=
        fun j mj => put_ne _ _ fun e => ni (e ▸ mj)
      obtain ⟨ps', log', b1, b2, b3, b4, b5⟩ := ih k c'
        (put ps i { ps i with ph := put (ps i).ph q.a (phase q.p q.W q.m cl o) }) log₁ (List.nodup_cons.1 n).2 (fun j mj => m j (List.mem_cons_of_mem _ mj))
        (by rw [same k List.mem_cons_self]; exact a2 k List.mem_cons_self)
        fun j mj => by rw [same j (List.mem_cons_of_mem _ mj)]; exact a2 j (List.mem_cons_of_mem _ mj)
      refine ⟨ps', log', r.trans b1, fun j mj => ?_, fun j nj => ?_, fun y => ?_, fun F => ?_⟩
      · rcases List.mem_cons.1 mj with rfl | mj
        · rw [b3 j ni, put_self]; exact put_self _ _ _
        · exact b2 j mj
      · rw [b3 j fun z => nj (List.mem_cons_of_mem _ z)]; exact put_ne _ _ fun e => nj (e ▸ List.mem_cons_self)
      · rw [b4, e1, List.mem_cons (b := i), or_and_right, or_assoc]
      · rw [wake, E_ask, re_act hi.2, a1, e2]; exact b5 F
omit hc h in
theorem adv_report {cl φ v i} {t : PS Pt Pb In Sl X O} (e : t.ph q.a = .at q.p q.W q.m cl φ) :
    Adv S uY Γ kind P B Q' γ s q (.report q.a v) (cl ++ [(φ, v)]) c c i t := fun _ _ _ _ => by
  simp only [Sum.party, e]; exact E_run_map _ _ _ _ _
omit hc in
theorem adv_begin {i l} {t : PS Pt Pb In Sl X O} (e : t.ph q.a = .idle) (r : rdAll rd i (Γ.G q.a) c = (true, c'))
    (p : pubs c' (Γ.G q.a) = some q.p) (may : SumMay Γ kind P Q' q l) (hi : i ∈ q.W) (ap : Approved t.appr i q.W q.m) :
    Adv S uY Γ kind P B Q' γ s q (.begin q.a q.m) [] c c' i t := fun _ _ _ _ => by
  simp only [Sum.party, e]
  rw [E_run_bind, E_infos h i _ c q.p _ r p]
  simp only [Option.bind_some, may.set, Option.map_some, if_pos (And.intro may.ok (And.intro hi ap))]
  exact E_run_map _ _ _ _ _

omit hc h in
theorem trace_bad {v : Nat → X} {F : List O × Table HX HY → Rat} (hF : ∀ vs τ, ¬ Said kind q vs → F (vs, τ) ≤ 0) :
    ∀ j vs τ, ¬ Said kind q vs → ((Std.trace Γ q.a q.p q.m v j vs).prog.run (lazy uY) τ).E F ≤ 0
  | 0, vs, τ, b => by rw [Std.trace, HP.prog, E_ret]; exact hF _ _ b
  | j + 1, vs, τ, b => by
    rw [Std.trace, Std.prog_hbind, E_run_bind]
    refine E_le_const _ Rat.le_refl fun r _ => ?_
    obtain ⟨_ | φ, τ'⟩ := r
    · exact Rat.le_trans (le_of_eq' (E_ret _ _ _ _)) (hF _ _ b)
    · refine trace_bad hF j _ _ fun k => b fun n w e s => ?_
      have l := (List.getElem?_eq_some_iff.1 e).1
      rw [k n w (by rw [List.getElem?_append_left l]; exact e) s, List.take_append_of_le_length (Nat.le_of_lt l)]

/-- Requests so far are made by parties on slots in use, and those on the slot a have numbers up to n. -/
structure Logs (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (U : List (Sl × Option In)) (a : Sl) (n : Nat)
    (log : GLog Pt In Sl X O) (seen : List (GReq Pt (Lab Sl In) X O)) : Prop where
  log : ∀ y ∈ log, Made Γ kind y.2 ∧ (y.2.r.lab.1, none) ∈ U ∧ (y.2.r.lab.1 = a → y.2.r.lab.2.2 ≤ n)
  seen : ∀ x ∈ seen, (x.r.lab.1, none) ∈ U ∧ (x.r.lab.1 = a → x.r.lab.2.2 ≤ n)

theorem rounds_le (hA : ∀ a p m vs φ, Yields (Γ.next a p m vs) (some φ) → B.adm (Γ.G a) φ) (hγ : OneGate Γ kind γ) {l}
    (may : SumMay Γ kind P Q' q l) {i : Pt} {hs : List Pt} (eh : honest P.cor q.W = i :: hs)
    (rs : ∀ j ∈ i :: hs, rdAll rd j (Γ.G q.a) c' = (true, c')) {U} (hU : (q.a, none) ∈ U)
    {F : List O × Table HX HY → Rat} {F' : List O × ReS Pt Pb In Sl X O HX HY S.σ → Rat} (h0 : ∀ r, 0 ≤ F' r)
    (bad : ∀ vs τ, ¬ Said kind q vs → F (vs, τ) ≤ 0) (ps₀ : Pt → PS Pt Pb In Sl X O)
    (fin : ∀ vs τ ps log seen n, Rest q.a ps₀ ps → Logs Γ kind U q.a n log seen → F (vs, τ) ≤ F' (vs, (ps, lo c' log seen s τ))) :
    ∀ (j : Nat) (x cl) (c : Cache Pb X) (ps log seen τ), cl.length + j ≤ q.d → (j = 0 → c = c') → Rest q.a ps₀ ps →
      Logs Γ kind U q.a cl.length log seen → Holds cl (c'.val B.x0) → (∀ z ∈ cl, ∃ vs, Yields (Γ.next q.a q.p q.m vs) (some z.1)) →
      Adv S uY Γ kind P B Q' γ s q x cl c c' i (ps i) → (∀ k ∈ hs, Adv S uY Γ kind P B Q' γ s q x cl c' c' k (ps k)) →
      ((Std.trace Γ q.a q.p q.m (c'.val B.x0) j (vals cl)).prog.run (lazy uY) τ).E F ≤
        ((rounds Γ kind P.cor q j x cl).run (reA S uY Γ kind P B Q' γ) (ps, lo c log seen s τ)).E F'
  | 0, x, cl, c, ps, log, seen, τ, _, e, r, L, _, _, _, _ => by
    rw [Std.trace, HP.prog, rounds, E_ret, E_ret, e rfl]; exact fin _ _ _ _ _ _ r L
  | j + 1, x, cl, c, ps, log, seen, τ, len, _, r, L, tr, ch, a1, a2 => by
    rw [Std.trace, Std.prog_hbind, rounds, E_run_bind, E_run_bind, re_hash]
    refine Run.E_hp _ _ fun o τ' d _ => ?_
    have y := det_yields d
    have ok : ∀ x, Sends Γ kind q.a q.W q.m cl o x → Q' x ∧ x.Ok B := fun x ⟨φ, e, k, e'⟩ => by
      subst e e'
      exact ⟨may.takes cl φ (by omega) ch y k, hA _ _ _ _ _ y, fun z m => let ⟨_, w⟩ := ch z m; hA _ _ _ _ _ w⟩
    obtain ⟨ps', log', b1, b2, -, b4, b5⟩ := E_wake (uY := uY) (γ := γ) (seen := seen) hc h d ok hs i c ps log
      (eh ▸ may.nodup.filter _) (fun j m => ⟨eh ▸ m, rs j m⟩) a1 a2
    have L' : ∀ y ∈ log', Made Γ kind y.2 ∧ (y.2.r.lab.1, none) ∈ U ∧ (y.2.r.lab.1 = q.a → y.2.r.lab.2.2 ≤ cl.length + 1) := fun z m => by
      rcases (b4 z).1 m with m | ⟨_, φ, rfl, _, e⟩
      · exact ⟨(L.log z m).1, (L.log z m).2.1, fun e => Nat.le_succ_of_le ((L.log z m).2.2 e)⟩
      · rw [e]; exact ⟨⟨_, _, _, _, _, _, rfl, y⟩, hU, fun _ => Nat.le_refl _⟩
    have S' : ∀ x ∈ seen, (x.r.lab.1, none) ∈ U ∧ (x.r.lab.1 = q.a → x.r.lab.2.2 ≤ cl.length + 1) := fun x m =>
      ⟨(L.seen x m).1, fun e => Nat.le_succ_of_le ((L.seen x m).2 e)⟩
    dsimp only
    rw [E_run_bind, eh, b5]
    cases o with
    | none => exact Rat.le_trans (le_of_eq' (E_ret _ _ _ _)) (Rat.le_trans (fin _ _ _ _ _ _ (r.trans b1) ⟨L', S'⟩) (le_of_eq' (E_ret _ _ _ _).symm))
    | some φ =>
      have next : ∀ seen', Logs Γ kind U q.a (cl.length + 1) log' seen' →
          ((Std.trace Γ q.a q.p q.m (c'.val B.x0) j (vals cl ++ [φ (c'.val B.x0)])).prog.run (lazy uY) τ').E F ≤
          ((rounds Γ kind P.cor q j (.report q.a (φ (c'.val B.x0))) (cl ++ [(φ, φ (c'.val B.x0))])).run (reA S uY Γ kind P B Q' γ)
            (ps', lo c' log' seen' s τ')).E F' := fun seen' L'' => by
        have := rounds_le hA hγ may eh rs hU h0 bad ps₀ fin j (.report q.a (φ (c'.val B.x0))) (cl ++ [(φ, φ (c'.val B.x0))]) c' ps' log'
          seen' τ' (by simp only [List.length_append, List.length_singleton]; omega) (fun _ => rfl) (r.trans b1)
          (by simpa only [List.length_append, List.length_singleton] using L'')
          (fun z m => (List.mem_append.1 m).elim (tr z) fun m => by rw [List.mem_singleton.1 m])
          (fun z m => (List.mem_append.1 m).elim (ch z) fun m => by rw [List.mem_singleton.1 m]; exact ⟨_, y⟩)
          (adv_report (b2 i List.mem_cons_self)) fun k m => adv_report (b2 k (List.mem_cons_of_mem _ m))
        simpa only [vals, List.map_append, List.map_cons, List.map_nil] using this
      dsimp only
      rw [E_run_bind]
      by_cases k : kind (cl.length + 1) = .silent
      · rw [if_pos k, E_ret]; dsimp only
        by_cases e : φ (c'.val B.x0) = q.said (vals cl)
        · rw [← e]; exact next seen ⟨L', S'⟩
        · refine Rat.le_trans (trace_bad bad j _ _ fun z => e ((z cl.length _ ?_ k).trans ?_)) (E_nonneg _ h0)
          · rw [List.getElem?_append_right (by simp [vals])]; simp [vals]
          · rw [List.take_left' (by simp [vals])]
      · have sn : Sends Γ kind q.a q.W q.m cl (some φ) (req Γ kind q.a q.W q.m cl φ) := ⟨φ, rfl, k, rfl⟩
        rw [if_neg k, re_look (x := req Γ kind q.a q.W q.m cl φ) ⟨fun m => absurd ((L.seen _ m).2 rfl) (Nat.not_succ_le_self _),
          ⟨⟨i, (b4 _).2 (.inr ⟨List.mem_cons_self, sn⟩)⟩, fun j m cj => (b4 _).2 (.inr ⟨eh ▸ mem_honest.2 ⟨m, hc ▸ cj⟩, sn⟩)⟩,
          fun _ => tr, fun g z m g' e => ?_⟩]
        · exact next _ ⟨L', fun x m => (List.mem_cons.1 m).elim (fun e => by rw [e]; exact ⟨hU, fun _ => Nat.le_refl _⟩) (S' x)⟩
        · rcases (b4 z).1 m with m | ⟨_, ψ, e1, _, e2⟩
          · have := hγ _ _ (L.log z m).1 ⟨_, _, _, _, _, _, rfl, y⟩ g' g e
            have w := (L.log z m).2.2 this.1
            rw [this.2] at w; exact absurd w (Nat.not_succ_le_self _)
          · cases e1; exact e2

omit hc h
abbrev AuS (Pt Pb In Sl X HX HY σ : Type) := ASt Pt Pb In Sl X × (σ × Table HX HY)
structure SumRel (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (u : ASt Pt Pb In Sl X) (ps : Pt → PS Pt Pb In Sl X O)
    (log : GLog Pt In Sl X O) (seen : List (GReq Pt (Lab Sl In) X O)) : Prop where
  appr : ∀ i W m, Approved u.appr i W m → Approved (ps i).appr i W m
  idle : ∀ i a, (a, none) ∉ u.used → (ps i).ph a = .idle
  log : ∀ y ∈ log, Made Γ kind y.2 ∧ (y.2.r.lab.1, none) ∈ u.used
  seen : ∀ x ∈ seen, (x.r.lab.1, none) ∈ u.used
noncomputable def auN (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (ρ : Rule Pt Pb In Sl O) (x0 : X) : ASt Pt Pb In Sl X →
    Call Pt Pb In Sl O → Prog ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) (List O × ASt Pt Pb In Sl X) := (auto Γ cor ρ x0).net
theorem session_le {ρ : Rule Pt Pb In Sl O} (hc : B.cor = P.cor) (h1 : Γ.once = true)
    (hA : ∀ a p m vs φ, Yields (Γ.next a p m vs) (some φ) → B.adm (Γ.G a) φ) (hγ : OneGate Γ kind γ)
    (may : ∀ q l, ρ.may q l → SumMay Γ kind P Q' q l) (ends : ∀ q vs, ρ.ends q vs → Said kind q vs)
    (h : ∀ q, S.hon s q = .pure (rd q, s)) {u : ASt Pt Pb In Sl X} (R : SumRel Γ kind u ps log seen) (q : Call Pt Pb In Sl O)
    {F : (List O × ASt Pt Pb In Sl X) × (S.σ × Table HX HY) → Rat} {F' : List O × ReS Pt Pb In Sl X O HX HY S.σ → Rat} (h0 : ∀ r, 0 ≤ F' r)
    (hF : ∀ vs u τ ps log seen, SumRel Γ kind u ps log seen → F ((vs, u), (s, τ)) ≤ F' (vs, (ps, lo u.c log seen s τ))) :
    ((auN Γ P.cor ρ B.x0 u q).run (low S uY) (s, τ)).E F ≤
      ((rounds Γ kind P.cor q q.d (.begin q.a q.m) []).run (reA S uY Γ kind P B Q' γ) (ps, lo u.c log seen s τ)).E F' := by
  have z := E_nonneg ((rounds Γ kind P.cor q q.d (.begin q.a q.m) []).run (reA S uY Γ kind P B Q' γ) (ps, lo u.c log seen s τ)) h0
  have nm : Γ.name q.a q.m = (q.a, none) := by simp [Prg.name, h1]
  simp only [auN, auto, nm]; split
  · next t =>
    have M := may q _ t.2.2.1
    rw [E_run_bind, E_lowL, E_ldAll h]; dsimp only; split
    · next k =>
      rw [M.all] at t k ⊢
      obtain ⟨i, hs, eh⟩ := List.exists_cons_of_ne_nil t.2.1
      generalize e : ldAll rd (Γ.G q.a) (honest P.cor q.W) u.c = x at k ⊢
      obtain ⟨b, c'⟩ := x
      obtain rfl : b = true := k.1
      obtain ⟨r1, r2⟩ := ldAll_true (eh ▸ e)
      have hm : ∀ j ∈ i :: hs, j ∈ honest P.cor q.W := fun j m => eh ▸ m
      rw [E_run_bind, E_lowR]
      refine rounds_le hc h hA hγ M eh r2 (U := (q.a, none) :: u.used) List.mem_cons_self h0 (fun vs τ b => ?_) ps
        (fun vs τ ps' log' seen' n r L => ?_) q.d _ [] u.c ps log seen τ (by simp) (fun e => absurd e (Nat.ne_of_gt M.pos))
        (fun _ => ⟨rfl, fun _ _ => rfl⟩) ⟨fun y m => ⟨(R.log y m).1, List.mem_cons_of_mem _ (R.log y m).2, fun e => absurd (e ▸ (R.log y m).2) t.1⟩,
          fun y m => ⟨List.mem_cons_of_mem _ (R.seen y m), fun e => absurd (e ▸ R.seen y m) t.1⟩⟩ nofun nofun
        (adv_begin h (R.idle _ _ t.1) r1 k.2 M (mem_honest.1 (hm i List.mem_cons_self)).1 (R.appr _ _ _ (M.appr i (hm i List.mem_cons_self))))
        fun j m => have m := List.mem_cons_of_mem i m
          adv_begin h (R.idle _ _ t.1) (r2 j m) k.2 M (mem_honest.1 (hm j m)).1 (R.appr _ _ _ (M.appr j (hm j m)))
      · dsimp only; rw [if_neg fun e => b (ends _ _ e), E_run_fail]; exact Rat.le_refl
      · dsimp only; split
        · rw [E_ret]
          exact hF vs ⟨c', u.appr, (q.a, none) :: u.used, _⟩ τ ps' log' seen' ⟨fun j W m a => (r j).1 ▸ R.appr j W m a, fun j a n => by
            rw [(r j).2 a fun e => n (e ▸ List.mem_cons_self)]; exact R.idle j a fun m => n (List.mem_cons_of_mem _ m),
            fun y m => ⟨(L.log y m).1, (L.log y m).2.1⟩, fun y m => (L.seen y m).1⟩
        · rw [E_run_fail]; exact h0 _
    · rw [E_run_fail]; exact z
  · rw [E_run_fail]; exact z

variable (S uY Γ P) in
noncomputable def auH (ρ : Rule Pt Pb In Sl O) (x0 : X) : Step (AuS Pt Pb In Sl X HX HY S.σ) (SH Pt In HX) (SB Pb HY) :=
  (sessions Γ P.cor ρ x0 uY S).hon
variable (S uY Γ P) in
noncomputable def auA (ρ : Rule Pt Pb In Sl O) (x0 : X) :
    Step (AuS Pt Pb In Sl X HX HY S.σ) (Call Pt Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY)) := (sessions Γ P.cor ρ x0 uY S).adv
variable (S uY Γ P) in
noncomputable def auI (ρ : Rule Pt Pb In Sl O) (x0 : X) : Dist (AuS Pt Pb In Sl X HX HY S.σ) := (sessions Γ P.cor ρ x0 uY S).init
variable (S uY Γ kind P B Q' γ) in
noncomputable def reI : Dist (ReS Pt Pb In Sl X O HX HY S.σ) := (schemeS Γ kind P uY ((fairSum B Q' γ).on S)).init
variable (Γ kind P A C) in
noncomputable def ntS : Unit → Call Pt Pb In Sl O ⊕ (A ⊕ HX) → Prog (SumA Pt In Sl X O HX A) (Arr.Echo.NC O HY C) ((List O ⊕ (C ⊕ HY)) × Unit) :=
  (sumNet Γ kind P.cor A C).step
section
variable {ρ : Rule Pt Pb In Sl O} {x0 : X} {u : ASt Pt Pb In Sl X}
theorem au_eq : sessions Γ P.cor ρ x0 uY S = ⟨_, auI S uY Γ P ρ x0, auH S uY Γ P ρ x0, auA S uY Γ P ρ x0⟩ := rfl
theorem re_eq : (sumNet Γ kind P.cor A C).on (schemeS Γ kind P uY ((fairSum B Q' γ).on S)) =
    ⟨Unit × ReS Pt Pb In Sl X O HX HY S.σ, (reI S uY Γ kind P B Q' γ).map fun z => ((), z),
      fun z q => (reH S uY Γ kind P B Q' γ z.2 q).map fun r => (r.1, (z.1, r.2)), wrap (ntS A C Γ kind P) (reA S uY Γ kind P B Q' γ)⟩ := rfl
theorem E_auI (G) : (auI S uY Γ P ρ x0).E G = S.init.E fun s => G ({}, (s, [])) := by
  show ((S.init.bind fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)).map fun z => (({} : ASt Pt Pb In Sl X), z)).E G = _
  simp only [E_map, E_bind, E_pure]
theorem E_reI (G) : (reI S uY Γ kind P B Q' γ).E G = S.init.E fun s => G (fun _ => {}, lo (fun _ => none) [] [] s []) := by
  show (((S.init.map fun s => ((((⟨fun _ => none, [], []⟩, []), []) : FS Pt Pb In Sl X O), s)).bind fun s =>
    (Dist.pure ([] : Table HX HY)).map fun t => (s, t)).map fun z => ((fun _ => {} : Pt → PS Pt Pb In Sl X O), z)).E G = _
  simp only [E_map, E_bind, E_pure]; rfl
theorem auH_hash (x G) : (auH S uY Γ P ρ x0 (u, s, τ) (.hash x)).E G = (lazy uY τ x).E fun r => G (.y r.1, (u, s, r.2)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_lowR S uY ..).trans (E_call _ _ _ _)))
theorem auH_appr (z a G) : (auH S uY Γ P ρ x0 (u, z) (.approve a)).E G = G (.unit, ({ u with appr := a :: u.appr }, z)) :=
  (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem auH_key (i G) : (auH S uY Γ P ρ x0 (u, s, τ) (.key i)).E G =
    ((read1 u.c i 0).run S.hon s).E fun r => G (.key r.1.1, ({ u with c := r.1.2 }, r.2, τ)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_lowL S uY ..))
theorem auA_l (z q G) : (auA S uY Γ P ρ x0 (u, z) (.inl q)).E G =
    ((auN Γ P.cor ρ x0 u q).run (low S uY) z).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem auA_r (z q G) : (auA S uY Γ P ρ x0 (u, z) (.inr q)).E G = (lowA S uY z q).E fun r => G (.inr r.1, (u, r.2)) := E_map _ _ _
theorem reH_hash (x G) : (reH S uY Γ kind P B Q' γ (ps, lo c log seen s τ) (.hash x)).E G =
    (lazy uY τ x).E fun r => G (.y r.1, (ps, lo c log seen s r.2)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((lo_hash (S := S) (uY := uY) (B := B) (Q' := Q') (γ := γ) ..).trans (E_call _ _ _ _)))
theorem reH_appr (z a G) : (reH S uY Γ kind P B Q' γ (ps, z) (.approve a)).E G =
    G (.unit, (put ps a.1 { ps a.1 with appr := a :: (ps a.1).appr }, z)) := (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem reH_key (i G) : (reH S uY Γ kind P B Q' γ (ps, lo c log seen s τ) (.key i)).E G =
    ((read1 c i 0).run S.hon s).E fun r => G (.key r.1.1, (ps, lo r.1.2 log seen r.2 τ)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_ask _ _ _ _ _).trans ((lo_info (S := S) (uY := uY) (B := B) (Q' := Q') (γ := γ) ..).trans
    (E_congr _ fun _ => E_ret _ _ _ _)))
theorem SumRel.approve (R : SumRel Γ kind u ps log seen) (a : Appr Pt In) :
    SumRel Γ kind { u with appr := a :: u.appr } (put ps a.1 { ps a.1 with appr := a :: (ps a.1).appr }) log seen := by
  refine ⟨fun j W m k => ?_, fun j b n => ?_, R.log, R.seen⟩
  · have k' : ((j, m, none) = a ∨ (j, m, some W) = a) ∨ Approved u.appr j W m := by
      simp only [Approved, List.mem_cons] at k ⊢; grind
    by_cases e : j = a.1
    · have := R.appr j W m
      rw [e, put_self, ← e]
      simp only [Approved, List.mem_cons] at k' this ⊢; grind
    · rw [put_ne _ _ e]
      exact R.appr j W m (k'.resolve_left fun z => z.elim (fun z => e (z ▸ rfl)) fun z => e (z ▸ rfl))
  · by_cases e : j = a.1
    · rw [e, put_self]; exact R.idle _ b n
    · rw [put_ne _ _ e]; exact R.idle j b n
end
/-- **Sums and conditional release complete.** With the coordinator sumNet, the parties over sums that arrive give all that the
machine for whole sessions gives. -/
theorem sums_complete {ρ : Rule Pt Pb In Sl O} (hc : B.cor = P.cor) (h1 : Γ.once = true)
    (hA : ∀ a p m vs φ, Yields (Γ.next a p m vs) (some φ) → B.adm (Γ.G a) φ) (hγ : OneGate Γ kind γ)
    (may : ∀ q l, ρ.may q l → SumMay Γ kind P Q' q l) (ends : ∀ q vs, ρ.ends q vs → Said kind q vs) (hS : Still S) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S) (sumNet Γ kind P.cor A C) (schemeS Γ kind P uY ((fairSum B Q' γ).on S)) := by
  obtain ⟨I, i0, i1, i2⟩ := hS
  rw [Realizes, au_eq, re_eq]
  refine Le.of_sim (fun (z : AuS Pt Pb In Sl X HX HY S.σ) (z' : Unit × ReS Pt Pb In Sl X O HX HY S.σ) =>
      ∃ ps log seen, z' = ((), (ps, lo z.1.c log seen z.2.1 z.2.2)) ∧ I z.2.1 ∧ SumRel Γ kind z.1 ps log seen)
    (fun f f' hf _ => ?_) (fun ⟨u, s, τ⟩ _ q ⟨ps, log, seen, e, i, R⟩ f f' hf _ => ?_) fun ⟨u, s, τ⟩ _ q ⟨ps, log, seen, e, i, R⟩ f f' hf h0 => ?_
  · dsimp only
    rw [E_map, E_auI, E_reI]
    exact E_mono_supp fun s hs => hf _ _ ⟨_, [], [], rfl, i0 s hs, fun _ _ _ a => a, fun _ _ _ => rfl, nofun, nofun⟩
  · subst e
    dsimp only at i R ⊢
    rw [E_map]
    cases q with
    | hash x => rw [auH_hash, reH_hash]; exact E_mono _ fun r => hf _ (u, s, r.2) _ ⟨ps, log, seen, rfl, i, R⟩
    | approve a => rw [auH_appr, reH_appr]; exact hf _ (_, s, τ) _ ⟨_, log, seen, rfl, i, R.approve a⟩
    | key j =>
      have h := fun q => choose_spec (i2 s q i)
      rw [auH_key, reH_key, E_rd1 h, E_rd1 h]
      exact hf _ (_, s, τ) _ ⟨ps, log, seen, rfl, i, R.appr, R.idle, R.log, R.seen⟩
  · subst e
    dsimp only at i R ⊢
    rw [E_wrap]
    rcases q with q | a | x
    · simp only [auA_l, ntS, sumNet, E_run_map]
      exact session_le hc h1 hA hγ may ends (fun q => choose_spec (i2 s q i)) R q (fun _ => h0 _)
        fun vs u τ ps log seen R => hf _ (u, s, τ) _ ⟨ps, log, seen, rfl, i, R⟩
    · simp only [auA_r, Sum.lowA_src, ntS, sumNet, E_run_map, re_src]
      exact E_mono_supp fun r hr => hf _ (u, r.2, τ) _ ⟨ps, log, seen, rfl, i1 s a r i hr, R⟩
    · simp only [auA_r, Sum.lowA_hash, ntS, sumNet, E_run_map, re_hash, E_call]
      exact E_mono _ fun r => hf _ (u, s, r.2) _ ⟨ps, log, seen, rfl, i, R⟩
/-- The same over any layer R that delivers sums through a relay. -/
theorem sums_complete_on {ρ : Rule Pt Pb In Sl O} (hc : B.cor = P.cor) (h1 : Γ.once = true)
    (hA : ∀ a p m vs φ, Yields (Γ.next a p m vs) (some φ) → B.adm (Γ.G a) φ) (hγ : OneGate Γ kind γ)
    (may : ∀ q l, ρ.may q l → SumMay Γ kind P Q' q l) (ends : ∀ q vs, ρ.ends q vs → Said kind q vs) (hS : Still S)
    {R : Res (GH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {relay} {δ : Rat} (hR : Realizes δ ((fairSum B Q' γ).on S) relay R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S) ((sumNet Γ kind P.cor A C).comp ((relay.left HX HY).right _ _)) (schemeS Γ kind P uY R) :=
  ((sums_complete hc h1 hA hγ may ends hS).trans ((hR.parL (oracle uY)).under (runS Γ kind P))).mono (le_of_eq' (Rat.zero_add δ))

end Frm.Arr
