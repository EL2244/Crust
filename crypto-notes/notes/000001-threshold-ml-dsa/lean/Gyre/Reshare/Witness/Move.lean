import Gyre.Reshare.Witness.Key
import Gyre.Reshare.Proof.Line
/-! # An honest run makes a key, moves it to another committee and signs -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header prepareAll readyIn spend sign_eq)
open Gyre.Engine.Witness (Path key_fits)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- The polynomial, in the old committee's point, whose value at 0 is newcomer j's share of entry k. -/
def giftPoly (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (K : Vec 5 Fq[X]) (new : Committee p)
    (j : Party p) (k : Fin (5 * 256)) : Fq[X] :=
  K k + ∑ e ∈ range new.f, new.point j ^ (e + 1) • tapePoly ω sid D h (1280 * e + k)
theorem giftPoly_deg {ω : Coins p} {sid D h K} {new : Committee p} {f : ℕ} (hK : ∀ i, (K i).natDegree ≤ f)
    (hτ : ∀ x, (tapePoly ω sid D h x).natDegree ≤ f) (j k) : (giftPoly ω sid D h K new j k).natDegree ≤ f :=
  (natDegree_add_le _ _).trans (max_le (hK k) (natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_smul_le _ _).trans (hτ _)))
/-- A fitting polynomial gives the newcomer the point of the new sharing. -/
theorem fitting_value {c : Committee p} (ok : c.Ok) {J : Finset (Party p)} (hJ : J ⊆ c.members) (hc : c.f + 1 ≤ #J)
    {Q : Fq[X]} (hQ : Q.natDegree ≤ c.f) {P : Poly p} (hP : c.cut P = P) (h : ∀ i ∈ J, c.at P i = Q.eval (c.point i)) : P 0 = Q.eval 0 := by
  have e := poly_ext ok hJ hc (c.natDegree_of_cut hP) hQ fun i hi => by rw [c.eval_poly]; exact h i hi
  rw [← e, Engine.Poly.eval_zero_poly]

section
variable (G : Γ.Good) (b : Bat p) {old : Name p}
include G
/-- One honest newcomer takes its share of a resharing that all honest old members sent. -/
theorem receive_one {c2 : Committee p} {J : Finset (Party p)} {t : State p} (hk' : b.task.kind = .reshare old c2)
    (ok : b.task.Ok) (hJ : J ⊆ honest b.task.com) (hcJ : #J = 2 * b.task.com.f + 1)
    (kk : Keyed Γ H E ω b.task J t) (hsaid : ∀ i ∈ J, (i, b.sid, Statement.shares (.dealt b.D b.h :: [.echoed, .echoed]) []) ∈ t.said)
    (hn : 1280 * c2.f ≤ size b.sid b.D) {j : Party p} (hj : j ∈ honest c2) :
    ∃ v, Next Γ H E ω t (t.keep j (.moved old c2 b.task.rows b.M (.dealt b.D b.h :: [.echoed, .echoed])) v) ∧
      v = fun i => (keyPoly Γ H E ω (.moved old c2 b.task.rows b.M (.dealt b.D b.h :: [.echoed, .echoed])) i).eval (c2.point j) := by
  set V : View p := .dealt b.D b.h :: [.echoed, .echoed]
  have hname : b.task.name = some old := by unfold Task.name; rw [hk']
  have hco : old.com = b.task.com := by unfold Task.com; rw [hk']
  have hsid : b.sid = (⟨.reshare old c2, b.task.rows⟩, b.M) := by
    obtain ⟨⟨kind, r⟩, M, D, h, own, pl⟩ := b; simp only at hk' ⊢; subst hk'; rfl
  have K := (kk old hname).1
  have hKc : ∀ i, (keyPoly Γ H E ω old i).natDegree ≤ b.task.com.f := fun i => hco ▸ K i
  have hfp : b.task.com.f ≤ p.f := ok.1.2.2.2.1
  have hJm : J ⊆ b.task.com.members := fun i hi => (mem_honest.1 (hJ hi)).1
  have hsh : sharing Γ H E ω b.sid V = (.tell ((List.finRange p.N).flatMap (gift c2 (keyPoly Γ H E ω old)
      (tapePoly ω b.sid b.D b.h))) .stop, true) := by
    simp only [V, sharing, hname, Option.elim]
    rw [hk']; exact tell_run _ _ old hn
  have fit : ∀ i ∈ J, ∀ k : Fin (5 * 256), (if i ∈ p.C then (fun _ => ([] : List Fq)) i else
      slice (node Γ H E ω t b.sid i V).1.sent j).getD k 0 =
        (giftPoly ω b.sid b.D b.h (keyPoly Γ H E ω old) c2 j k).eval (b.task.com.point i) := by
    intro i hi k
    rw [if_neg (mem_honest.1 (hJ hi)).2, (node_at b G kk hi [.echoed, .echoed]).1, hsh]
    exact slice_gift c2 _ _ _ j k
  let P : Fin (5 * 256) → Poly p := fun k e => (giftPoly ω b.sid b.D b.h (keyPoly Γ H E ω old) c2 j k).coeff e
  have deg : ∀ k, (giftPoly ω b.sid b.D b.h (keyPoly Γ H E ω old) c2 j k).natDegree ≤ b.task.com.f :=
    giftPoly_deg (ω := ω) (new := c2) hKc (fun x => (tape_at b j x).1) j
  have hfitting : Fitting Γ H E ω t b.sid old j V J (fun _ => []) P := fun k => by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hco]; funext e; simp only [Committee.cut, P]; split
      · rfl
      · exact (coeff_eq_zero_of_natDegree_lt (by have := deg k; omega)).symm
    · rw [fit i hi k, hco]
      exact coef_at _ ((deg k).trans hfp) i
  refine ⟨fun k => epsilon (Fitting Γ H E ω t b.sid old j V J (fun _ => [])) k 0, ?_, ?_⟩
  · exact next_receive (Γ := Γ) (H := H) (E := E) (ω := ω) (s := t) (sid := b.sid) (old := old) (new := c2) (j := j) (V := V)
      (J := J) (v := fun _ => []) (by rw [hsid]) ⟨by rw [hsid], (mem_honest.1 hj).2, (mem_honest.1 hj).1, ok, hco ▸ hJm,
        hco ▸ hcJ.ge, fun i hi => .inr (hsaid i hi), ⟨P, hfitting⟩⟩
  · funext k
    obtain hP := epsilon_spec (p := Fitting Γ H E ω t b.sid old j V J (fun _ => [])) ⟨P, hfitting⟩ k
    have e1 := fitting_value (c := old.com) (by rw [hco]; exact ok.1) (hco ▸ hJm) (by rw [hcJ, hco]; omega)
      (Q := giftPoly ω b.sid b.D b.h (keyPoly Γ H E ω old) c2 j k) (hco ▸ deg k) hP.1
      fun i hi => by rw [hP.2 i hi, fit i hi k, hco]
    rw [e1, eval_moved]
    simp only [giftPoly, hsid]
end

/-- All honest newcomers take their shares, one after another. -/
theorem receive_all (G : Γ.Good) (b : Bat p) {old : Name p} {c2 : Committee p} {J : Finset (Party p)} (hk' : b.task.kind = .reshare old c2)
    (ok : b.task.Ok) (hJ : J ⊆ honest b.task.com) (hcJ : #J = 2 * b.task.com.f + 1) (hn : 1280 * c2.f ≤ size b.sid b.D)
    (L : List (Party p)) (hL : ∀ j ∈ L, j ∈ honest c2) {t : State p} (kk : Keyed Γ H E ω b.task J t)
    (hsaid : ∀ i ∈ J, (i, b.sid, Statement.shares (.dealt b.D b.h :: [.echoed, .echoed]) []) ∈ t.said) :
    ∃ t', Later Γ H E ω t t' ∧ Mono Γ H E ω t t' ∧ t'.procs = t.procs ∧ ∀ j ∈ L,
      (j, (.moved old c2 b.task.rows b.M (.dealt b.D b.h :: [.echoed, .echoed]) : Name p),
        fun i => (keyPoly Γ H E ω (.moved old c2 b.task.rows b.M (.dealt b.D b.h :: [.echoed, .echoed])) i).eval (c2.point j))
        ∈ t'.disk := by
  induction L generalizing t with
  | nil => exact ⟨t, .refl, .refl _, rfl, by simp⟩
  | cons j L ih =>
    obtain ⟨v, nx, hv⟩ := receive_one G b hk' ok hJ hcJ kk hsaid hn (hL j (by simp))
    have m : Mono Γ H E ω t (t.keep j (.moved old c2 b.task.rows b.M (.dealt b.D b.h :: [.echoed, .echoed])) v) :=
      ⟨fun x hx => (List.mem_append.1 hx).imp_right fun hx => by obtain rfl := List.mem_singleton.1 hx; exact hv,
        fun _ h => h, List.prefix_append .., fun _ h => h, rfl⟩
    obtain ⟨t', l, m', pr, h⟩ := ih (fun i hi => hL i (by simp [hi])) (kk.mono m) fun i hi => m.said (hsaid i hi)
    refine ⟨t', .head nx l, m.trans m', pr, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [← hv]; exact m'.disk.subset (List.mem_append_right _ (List.mem_singleton_self _))
    · exact h i hi

variable (G : Γ.Good) {s : State p} {name : Name p} {T : List (Task p)}
include G
/-- The honest members of a committee that holds a key reach the place at which a resharing sends its shares. -/
theorem Holds.to_gift (h : Holds Γ H E ω s name T) (c2 : Committee p) (r2 : ℕ) (hp : Roomy name.com r2 (1280 * c2.f)) (ok2 : c2.Ok)
    (hl : s.procs.length + #(honest name.com) ≤ p.procs) :
    let b := whole ω ⟨.reshare name c2, r2⟩ (listing name.com s.procs.length)
    ∃ s', Holds Γ H E ω s' name (b.task :: T) ∧ s'.procs.length = s.procs.length + #(honest name.com) ∧
      At b.M s' (honest name.com) (b.proc [.echoed, .echoed]) ∧ sharing Γ H E ω b.sid (.dealt b.D b.h :: [.echoed, .echoed]) =
        (.tell ((List.finRange p.N).flatMap (gift c2 (keyPoly Γ H E ω name) (tapePoly ω b.sid b.D b.h))) .stop, true) := by
  intro b
  have hq : 2 * name.com.f + 1 ≤ #(honest name.com) := hp.ok.2.1.trans hp.quorum
  have kk : Keyed Γ H E ω b.task (honest name.com) s := h.keyed rfl
  obtain ⟨s₀, l₀, m₀, n₀, a₀⟩ := begin (Γ := Γ) (H := H) (E := E) (ω := ω) (s := s) (fun _ _ h => h) b.task ⟨hp.ok, ok2⟩
    hp.quorum hp.cap hl fun n hn i hi => by rw [(kk n hn).2 i hi]; rfl
  have hn : 1280 * c2.f ≤ size b.sid b.D := hp.values _ _
  have hsh : (sharing Γ H E ω b.sid [.dealt b.D b.h]).1 =
      moveRest ((List.finRange p.N).flatMap (gift c2 (keyPoly Γ H E ω name) (tapePoly ω b.sid b.D b.h))) := if_pos hn
  obtain ⟨s₁, l₁, m₁, f₁, a₁, -⟩ := drive b G (hp.quorum.trans (side_le a₀)) hq hp.ok.2.2.2.1 [.echoed, .echoed] (kk.mono m₀) a₀
    (by rw [hsh]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩)
  have n₁ := f₁.1.trans n₀
  exact ⟨s₁, ⟨h.reached.trans (l₀.trans l₁), h.mono.trans (m₀.trans m₁), h.runs.step (l₀.trans l₁) n₁ a₁ fun _ => rfl, h.low,
    fun j hj => (m₀.trans m₁).stored (h.stored j hj)⟩, n₁, a₁, tell_run _ _ name hn⟩
/-- They move the key to another committee, whose honest members then hold it. -/
theorem Holds.moves (h : Holds Γ H E ω s name T) (c2 : Committee p) (r2 : ℕ) (hp : Roomy name.com r2 (1280 * c2.f)) (ok2 : c2.Ok)
    (hl : s.procs.length + #(honest name.com) ≤ p.procs) :
    ∃ s' M V, Holds Γ H E ω s' (.moved name c2 r2 M V) (⟨.reshare name c2, r2⟩ :: T) ∧
      s'.procs.length = s.procs.length + #(honest name.com) ∧
      ∀ i, (keyPoly Γ H E ω (.moved name c2 r2 M V) i).eval 0 = (keyPoly Γ H E ω name i).eval 0 := by
  obtain ⟨s₁, h₁, n₁, a₁, hsh⟩ := h.to_gift G c2 r2 hp ok2 hl
  set b := whole ω ⟨.reshare name c2, r2⟩ (listing name.com s.procs.length)
  have kk : Keyed Γ H E ω b.task (honest name.com) s₁ := h₁.keyed rfl
  obtain ⟨s₂, l₂, m₂, f₂, a₂, q⟩ := all_gift b G kk a₁ rfl hsh
  obtain ⟨J, hJ, hcJ⟩ := exists_subset_card_eq (hp.ok.2.1.trans hp.quorum)
  obtain ⟨s₃, l₃, m₃, p₃, h₃⟩ := receive_all G b rfl ⟨hp.ok, ok2⟩ hJ hcJ (hp.values _ _) (honest c2).toList
    (fun j hj => mem_toList.1 hj) (t := s₂) (fun n hn => ⟨(kk n hn).1, fun j hj => m₂.stored ((kk n hn).2 j (hJ hj))⟩)
    fun i hi => (q i (hJ hi)).1
  have mono := h₁.mono.trans (m₂.trans m₃)
  refine ⟨s₃, _, _, ⟨h₁.reached.trans (l₂.trans l₃), mono, fun x hx => ?_, degree_moved _ _ _ _ _ _,
    fun j hj => stored_true mono (h₃ j (mem_toList.2 hj))⟩, by rw [p₃, f₂.1, n₁], fun i => zero_moved ..⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have hn₁ : n < s₁.procs.length := by rw [← f₂.1, ← p₃]; exact hn
  obtain ⟨y, hy, -, e, -⟩ := (Later.extends (l₂.trans l₃)).procs n _ (List.getElem?_eq_getElem hn₁)
  rw [List.getElem?_eq_getElem hn, Option.some.injEq] at hy
  rw [hy, e]; exact h₁.runs _ (List.getElem_mem hn₁)
/-- They prepare and check one attempt, follow the path `W` of its set, and send their shares of its last vector. -/
theorem Holds.signs (h : Holds Γ H E ω s name T) (r3 : ℕ) (hp : Roomy name.com r3 (2944 + Γ.len)) (hlen : 0 < Γ.len)
    (hl : s.procs.length + #(honest name.com) ≤ p.procs) {o r s1 W last}
    (hall : (prepareAll Γ (E name.key.1) 1 (tapeClear ω (⟨.sign name 0 1, r3⟩, listing name.com s.procs.length) (honest name.com)
      (whole ω ⟨.sign name 0 1, r3⟩ (listing name.com s.procs.length)).h)).run = (o, [.ret (some r)]))
    (ho : (o.map List.length).sum ≤ 16 ^ 6) (hs1 : (fun i => (keyPoly Γ H E ω name i).eval 0) = s1)
    (pth : ∀ key l, Path key (spend Γ H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 s1 0 2 none [r]) l W ∧
      ∃ y, ((spend Γ H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 s1 0 2 none [r]).run (W : View p)).1 = .tell last y) :
    let b := whole ω ⟨.sign name 0 1, r3⟩ (listing name.com s.procs.length)
    ∃ s' U d, ∃ P : List Fq[X], Holds Γ H E ω s' name (b.task :: T) ∧ P.map (eval 0) = last ∧ (∀ x ∈ P, x.natDegree ≤ name.com.f) ∧
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) =
        spend Γ H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 s1 0 2 none [r] ∧
      (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ W))).1 = .tell P d ∧ At b.M s' (honest name.com) (b.proc (U ++ W ++ [.told])) ∧
      ∀ j ∈ honest name.com, (j, b.sid, Statement.shares (.dealt b.D b.h :: (U ++ W)) (P.map (eval (name.com.point j)))) ∈ s'.said ∧
        ∃ n, (b.sid, Event.dealt b.D b.h :: (U ++ W), n) ∈ s'.first := by
  intro b
  have hq : 2 * name.com.f + 1 ≤ #(honest name.com) := hp.ok.2.1.trans hp.quorum
  have hfp := hp.ok.2.2.2.1
  have kk : Keyed Γ H E ω b.task (honest name.com) s := h.keyed rfl
  obtain ⟨s₀, l₀, m₀, n₀, a₀⟩ := begin (Γ := Γ) (H := H) (E := E) (ω := ω) (s := s) (fun _ _ h => h) b.task ⟨hp.ok, trivial⟩
    hp.quorum hp.cap hl fun n hn i hi => by rw [(kk n hn).2 i hi]; rfl
  have hs : 2944 + Γ.len ≤ size b.sid b.D := hp.values _ _
  replace hall : (prepareAll Γ (E name.key.1) 1 (tapeClear ω b.sid b.D b.h)).run = (o, [.ret (some r)]) := hall
  have hB : min 1 ((size b.sid b.D - 2944) / Γ.len) = 1 := min_eq_left ((Nat.le_div_iff_mul_le hlen).2 (by omega))
  obtain ⟨U, -, mv, h1, h2⟩ := to_lock (H := H) (E := E) G b hp.quorum hq hfp (kk.mono m₀) a₀
    (c := prepareAll Γ (E name.key.1) 1 (tapeClear ω b.sid b.D b.h)) (rest := fun left => spend Γ H
      (.of (name.key.1, E name.key.1) name.key.2) name.key.2 s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ size b.sid b.D by omega)).trans ?_
      rw [hB, sign_eq, ← hs1]; rfl) (by rw [hall]; exact ho)
  rw [hall] at h1
  replace h1 : (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) =
    spend Γ H (.of (name.key.1, E name.key.1) name.key.2) name.key.2 s1 0 2 none [r] := h1
  obtain ⟨pth, y, f⟩ := pth (∃ c, b.task.kind = .keygen c) (sharing Γ H E ω b.sid (.dealt b.D b.h :: U)).2
  rw [← h1] at pth f
  obtain ⟨e1, e2⟩ := clear_append (Γ := Γ) (H := H) (E := E) (ω := ω) b U W
  rw [h2, Bool.true_or] at e2
  replace e1 := e1.trans f
  obtain ⟨j₀, hj₀⟩ : (honest name.com).Nonempty := card_pos.1 (by omega)
  have low := (node_at b G kk hj₀ (U ++ W)).2
  generalize hd : (sharing Γ H E ω b.sid (.dealt b.D b.h :: (U ++ W))).1 = d at e1 low
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases e1
  obtain ⟨s', l', m', f', a', q⟩ := mv.then fun s₁ m₁ a₁ =>
    (drive b G (hp.quorum.trans (side_le a₁)) hq hfp _ ((kk.mono m₀).mono m₁) a₁ pth).then
      fun s₂ m₂ a₂ => all_tell b G (((kk.mono m₀).mono m₁).mono m₂) a₂ nofun (Prod.ext hd e2)
  exact ⟨s', U, d, P, ⟨h.reached.trans (l₀.trans l'), h.mono.trans (m₀.trans m'),
    h.runs.step (l₀.trans l') (f'.1.trans n₀) a' fun _ => rfl, h.low, fun j hj => (m₀.trans m').stored (h.stored j hj)⟩,
    (Plan.tell.inj e1).1, low.1, h1, hd, a', q⟩
/-- For each key there are dealings on which the first batch makes it. -/
theorem key_coins (c : Committee p) (r : ℕ) (hp : Roomy c r 14488) (hl : #(honest c) ≤ p.procs) (k : KeyDraw) :
    ∃ (d : Party p → Rows p (Poly p)) (κ : KeyTape Fq), (keyPrepare κ).run.2 = some k.material ∧ ∀ ω : Coins p,
      (∀ i ∈ honest c, ω.of ((listing c 0 i).getD 0) = d i) → ∃ s name, Holds Γ H E ω s name [⟨.keygen c, r⟩] ∧
        s.procs.length = #(honest c) ∧ name.key = (k.2.2, image (E k.2.2) k.key) ∧ name.com = c ∧ name.root = name ∧
        (c.Fit → name.Fit) ∧ (fun i => (keyPoly Γ H E ω name i).eval 0) = k.material.s1 ∧
        ∃ U, (∀ r, .coin r ∈ U → r = .of 1) ∧ At (listing c 0) s (honest c) ((whole ω ⟨.keygen c, r⟩ (listing c 0)).proc U) := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  have hκ := hΨ (fun _ => Engine.Witness.low) k
  rw [hk₀] at hκ
  obtain ⟨d, hd⟩ := realize c hp.ok fun y => nth (Ψ (fun _ => Engine.Witness.low, k)).1 (y - 2944)
  refine ⟨d, _, congrArg Prod.snd hκ, fun ω hω => ?_⟩
  rw [← hF]
  refine makes_key G c r hp hl ho ((congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ)
  rw [hd ω ⟨.keygen c, r⟩ _ rfl hω _ (lt_of_lt_of_le (show 2944 + i.val < 14488 by have := i.2; omega) (hp.values _ _)),
    Nat.add_sub_cancel_left, nth_val]
omit G in
/-- Coins that give the honest members of c their dealings in the first batch. -/
theorem first_batch (c : Committee p) (hl : #(honest c) ≤ p.procs) (d : Party p → Rows p (Poly p)) :
    ∃ ω : Coins p, ∀ i ∈ honest c, ω.of ((listing c 0 i).getD 0) = d i := by
  refine ⟨fun n => (honest c).toList[n.val]?.elim 0 d, fun i hi => ?_⟩
  have h : i ∈ (honest c).toList := mem_toList.2 hi
  have hl' : (honest c).toList.idxOf i < #(honest c) := by simpa using List.idxOf_lt_length_of_mem h
  simp only [listing, if_pos hi, Option.getD_some, Coins.of, zero_add]
  rw [Engine.nth_lt _ _ (by omega)]
  simp [List.getElem?_idxOf h]
omit G in
/-- Coins that give the honest members of c₁ their dealings in the first batch, and those of c₂ theirs in a later one. -/
theorem two_batches (c₁ c₂ : Committee p) (base : ℕ) (hb : #(honest c₁) ≤ base) (hl : base + #(honest c₂) ≤ p.procs)
    (d d' : Party p → Rows p (Poly p)) : ∃ ω : Coins p, (∀ i ∈ honest c₁, ω.of ((listing c₁ 0 i).getD 0) = d i) ∧
      ∀ i ∈ honest c₂, ω.of ((listing c₂ base i).getD 0) = d' i := by
  refine ⟨fun n => if n.val < #(honest c₁) then (honest c₁).toList[n.val]?.elim 0 d
    else (honest c₂).toList[n.val - base]?.elim 0 d', fun i hi => ?_, fun i hi => ?_⟩
  · have hl' : (honest c₁).toList.idxOf i < #(honest c₁) := by simpa using List.idxOf_lt_length_of_mem (mem_toList.2 hi)
    simp only [listing, if_pos hi, Option.getD_some, Coins.of, zero_add]
    rw [Engine.nth_lt _ _ (by omega)]
    simp [hl']
  · have h : i ∈ (honest c₂).toList := mem_toList.2 hi
    have hl' : (honest c₂).toList.idxOf i < #(honest c₂) := by simpa using List.idxOf_lt_length_of_mem h
    simp only [listing, if_pos hi, Option.getD_some, Coins.of]
    rw [Engine.nth_lt _ _ (by omega)]
    simp [show ¬ base + (honest c₂).toList.idxOf i < #(honest c₁) by omega, List.getElem?_idxOf h]
end Gyre.Reshare.Witness
