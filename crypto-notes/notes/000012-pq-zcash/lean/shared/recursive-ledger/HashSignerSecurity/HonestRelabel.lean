import HashSignerSecurity.TargetOffValues
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem gen_rel (ω : Om t Q) {zp rB rB' rH rH' r8 r8' bH bH' b8 b8' hp hp'} (q : Qry t)
    (hB : ∀ u, q = .b11 (ω.seed u) ∨ q = .b9 (ω.k1 u) ∨ q = .b12 (ω.k2 u) → (rB' u ↔ rB u))
    (hH : ∀ i, q = .evH (ptH A mk ω i) → (rH' i ↔ rH i))
    (h8 : ∀ u o c m, q = .ev8 (ω.p u, (ω.R u (o, m), c), m) → (r8' u m ↔ r8 u m))
    (eH : ∀ x, q = .evH x → bH' x = bH x) (e8 : ∀ x, q = .ev8 x → b8' x = b8 x)
    (ep : ∀ u r m, q = .sign u m ∨ (q.isEval ∧ r8 u m) → hp' u (r, m) = hp u (r, m)) :
    gen A mk ω zp rB' rH' r8' bH' b8' hp' q = gen A mk ω zp rB rH r8 bH b8 hp q := by
  cases q with
  | pub u => rfl
  | sign u m => simp only [gen, fun r => ep u r m (Or.inl rfl)]
  | corrupt u => rfl
  | evH x =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hH i (by rw [k])) (fun _ _ => rfl) (eH x rfl)
  | ev8 x =>
    have : ∀ i, own ω r8' i x ↔ own ω r8 i x := fun i => and_congr_left fun k => and_congr_right fun ⟨o, e⟩ => h8 _ o i.2.1.2 _ (by rw [e, ← k]; rfl)
    simp only [gen]; congr 1
    · exact ovr_congr this (fun i k => ep _ _ _ (Or.inr ⟨rfl, k.1.2⟩)) (congrArg (·.2) (e8 x rfl))
    · exact ovr_congr this (fun _ _ => rfl) (congrArg (·.1) (e8 x rfl))
  | b11 s =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hB i (.inl (by rw [k]))) (fun _ _ => rfl) rfl
  | b9 s =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hB i (.inr (.inl (by rw [k])))) (fun _ _ => rfl) rfl
  | b12 s =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hB i (.inr (.inr (by rw [k])))) (fun _ _ => rfl) rfl

theorem hon_at {ω : Om t Q} (g : Good A ω) {X : Type} (v : t.U → _ → X) (bg) {u y} (h : ∃ o, ω.R u (o, y.2) = y.1.1) :
    ovr (hon ω) (fun i => v i.1 i.2) bg (pt8 ω (u, y)) = v u y :=
  ovr_at (i := (u, y)) ⟨⟨h, trivial⟩, rfl⟩ fun i' h => Prod.ext (g.2.2.2.1 (congrArg (·.1) h.2)) (congrArg (·.2) h.2)
theorem hon_inj {ω : Om t Q} (g : Good A ω) {X : Type} {v v' : t.U → _ → X} {bg bg'} (a : ovr (hon ω) (fun i => v i.1 i.2) bg = ovr (hon ω) (fun i => v' i.1 i.2) bg')
    (b : (fun u y => if ∃ o, ω.R u (o, y.2) = y.1.1 then bg (pt8 ω (u, y)) else v u y) = fun u y => if ∃ o, ω.R u (o, y.2) = y.1.1 then bg' (pt8 ω (u, y)) else v' u y) : bg = bg' ∧ v = v' := by
  refine ⟨ovr_bg a ?_, funext fun u => funext fun y => ?_⟩
  · rintro i _ ⟨⟨k, -⟩, rfl⟩
    simpa only [if_pos k] using congrFun (congrFun b i.1) i.2
  · by_cases k : ∃ o, ω.R u (o, y.2) = y.1.1
    · rw [← hon_at A g v bg k, a, hon_at A g v' bg' k]
    · simpa only [if_neg k] using congrFun (congrFun b u) y
theorem psi0_real {ω : Oq t Q} (g : Good A ω.1) (θ q) :
    real A mk (psi0 A mk ω).1.world q = ans0 A mk ω θ q := by
  have p : ∀ u, (psi0 A mk ω).1.world.P u = ω.1.p u := wP A mk g []
  have s : ∀ u, (psi0 A mk ω).1.world.S u = ω.1.S u := wS A mk g []
  have r : ∀ u, (psi0 A mk ω).1.world.R u = ω.1.R u := wR A mk g []
  have v : ∀ u, tabW A mk (psi0 A mk ω).1.world u = ω.1.V u := wV A mk g []
  cases q with
  | pub u => simp only [real, ans0, gen, p, s, v]
  | sign u m =>
    simp only [real, ans0, gen, p, s, v, r]
    rw [A.pick_congr _ _ (fun r => ω.2.Zp u (r, m)) fun o c => hon_at A g ω.2.Zp ω.1.Z8 (y := (_, m)) ⟨o, rfl⟩]
    cases e : A.pick _ _ with
    | none => rfl
    | some r =>
      have : (psi0 A mk ω).1.world.H8 (ω.1.p u, r, m) = _ := hon_at A g ω.2.Hp ω.1.H8 (y := (r, m)) ((A.pick_own _ _ _ e).imp fun _ => .symm)
      simp only [this]
  | corrupt u => rfl
  | ev8 x => rfl
  | _ => simp only [real, ans0, gen, true_and]; rfl
theorem psi0_inj {ω ω' : Oq t Q} (g : Good A ω.1) (g' : Good A ω'.1) (h : psi0 A mk ω = psi0 A mk ω') :
    ω = ω' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have n8 : ∀ ω : Om t Q, h8 ω [] = ω.H8 := fun ω => funext fun x => ovr_off fun i k => by
    simpa [lst] using k.1
  have e : ({ω.1 with H8 := ω'.1.H8, Z8 := ω'.1.Z8} : Om t Q) = ω'.1 := by
    refine psi_inj A mk (ω := {ω.1 with H8 := ω'.1.H8, Z8 := ω'.1.Z8}) g g' [] ?_
    exact Om.ext (congrArg Om.seed h1 :) (congrArg Om.B11 h1 :) (congrArg Om.B9 h1 :) (congrArg Om.B12 h1 :)
      (congrArg Om.H h1 :) ((n8 _).trans (n8 ω'.1).symm) rfl (congrArg Om.k1 h1 :) (congrArg Om.k2 h1 :)
      (congrArg Om.p h1 :) (congrArg Om.S h1 :) (congrArg Om.R h1 :) (congrArg Om.V h1 :) (congrArg Om.L h1 :)
  have eR : ω.1.R = ω'.1.R := (congrArg Om.R e :)
  have ep : pt8 ω.1 = pt8 ω'.1 := (congrArg pt8 e :)
  have eh : hon ω.1 = hon ω'.1 := (congrArg hon e :)
  have a := congrArg Om.H8 h1; have b := congrArg Ex.Hp h2; have c := congrArg Om.Z8 h1; have d := congrArg Ex.Zp h2
  simp only [psi0, ← eh, ← eR, ← ep] at a b c d
  have x := hon_inj A g a b; have y := hon_inj A g c d
  exact Prod.ext (by rw [← e, ← x.1, ← y.1]) (Ex.ext x.2 y.2 (congrArg Ex.cH h2 :) (congrArg Ex.c8 h2 :))
theorem ans01 {ω : Oq t Q} (g : Good A ω.1) {θ q} (h : ¬ S1 ω θ q) :
    ans0 A mk ω θ q = ans1 A mk ω θ q := by
  refine gen_rel A mk _ q (fun u k => ?_) (fun _ _ => Iff.rfl) (fun u o c m k => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_contra z
    rcases k with k | k | k
    · exact h (.inl ⟨u, z, k⟩)
    · exact h (.inr (.inl ⟨u, z, k⟩))
    · exact h (.inr (.inr (.inl ⟨u, z, k⟩)))
  · refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_contra z
    exact h (.inr (.inr (.inr ⟨(u, o, m), not_or.1 z, g.2.2.2.1, _, k⟩)))
theorem asked_suf {α β : Type} {θ : List (α × β)} {q} (h : asked θ q) : ∃ η a, (q, a) :: η <:+ θ := by
  obtain ⟨a, h⟩ := h
  obtain ⟨s, r, rfl⟩ := List.append_of_mem h
  exact ⟨r, a, List.suffix_append _ _⟩
theorem asked_up {α β : Type} {η θ : List (α × β)} {q} (s : η <:+ θ) (h : asked η q) : asked θ q :=
  h.imp fun _ k => s.subset k
theorem suf_tail {α : Type} {e : α} {η θ : List α} (s : e :: η <:+ θ) : η <:+ θ :=
  (List.suffix_cons _ _).trans s
theorem win_E1 {ω : Oq t Q} (g : Good A ω.1) {θ : Hist t} (h : WinQ A mk Q (psi0 A mk ω).1.world θ)
    (cl : Clean (S1 ω) θ) : E1 A mk ω.1 θ := by
  have p : ∀ u, (psi0 A mk ω).1.world.P u = ω.1.p u := wP A mk g []
  have s : ∀ u, (psi0 A mk ω).1.world.S u = ω.1.S u := wS A mk g []
  have v : ∀ u, tabW A mk (psi0 A mk ω).1.world u = ω.1.V u := wV A mk g []
  have eH : (psi0 A mk ω).1.world.H = allH A mk ω.1 := by simp only [allH, true_and]; rfl
  obtain ⟨u, m, hQ, hc, hs, h⟩ := h
  simp only [p, s, v, eH] at h
  refine ⟨g, u, m, hQ, hc, h.imp id fun ⟨r, a, d⟩ => ⟨r, a, ?_⟩⟩
  have n : ∀ i, ¬ hon ω.1 i (ω.1.p u, r, m) := by
    rintro ⟨u', r', m'⟩ ⟨⟨⟨o, k⟩, -⟩, e⟩
    simp only [pt8, Prod.mk.injEq] at e k
    obtain ⟨e1, rfl, rfl⟩ := e
    obtain rfl := g.2.2.2.1 e1
    obtain ⟨η, b, sf⟩ := asked_suf a
    exact cl η _ b sf (.inr (.inr (.inr ⟨(u', o, m'), ⟨fun c => hc (asked_up (suf_tail sf) c),
      fun c => hs (asked_up (suf_tail sf) c)⟩, g.2.2.2.1, r'.2, by rw [k]⟩)))
  rwa [show (psi0 A mk ω).1.world.H8 (ω.1.p u, r, m) = ω.1.H8 _ from ovr_off (Rel := hon ω.1) (val := fun i => ω.2.Hp i.1 i.2) (bg := ω.1.H8) n, show (psi0 A mk ω).1.world.Z8 (ω.1.p u, r, m) = ω.1.Z8 _ from ovr_off (Rel := hon ω.1) (val := fun i => ω.2.Zp i.1 i.2) (bg := ω.1.Z8) n] at d

section lists
variable (R : t.U → t.M → Option (t.R × t.C))
theorem stp_cases (θ : Hist t) (u l q) : stp R θ u l q = l ∨
    ∃ r m, (q = .sign u m ∧ R u m = some r) ∧ ¬ cor θ u ∧ stp R θ u l q = ins l (r, m) := by
  cases q with
  | sign u' m =>
    by_cases k : u' = u ∧ ¬ cor θ u
    · obtain ⟨rfl, k⟩ := k
      cases e : R u' m with
      | none => left; simp [stp, e]
      | some r => right; exact ⟨r, m, ⟨rfl, e⟩, k, by simp [stp, k, e]⟩
    · left; simp only [stp, if_neg k]
  | _ => left; rfl
theorem stp_ev (θ : Hist t) (u l) {q : Qry t} (h : q.isEval) : stp R θ u l q = l := by
  cases q <;> first | rfl | simp [Qry.isEval] at h
theorem R1 (θ : Hist t) (u) : (lstR R θ u).Nodup := by
  induction θ with
  | nil => simp [lstR]
  | cons e θ ih =>
    rw [lstR]
    rcases stp_cases R θ u (lstR R θ u) e.1 with h | ⟨o, m, -, -, h⟩ <;> rw [h]
    · exact ih
    · exact ins_nodup _ ih
theorem lstR_prefix_mono {η θ : Hist t} (h : η <:+ θ) (u) :
    lstR R η u <+: lstR R θ u ∧ (cor η u → lstR R θ u = lstR R η u) := by
  obtain ⟨s, rfl⟩ := h
  induction s with
  | nil => exact ⟨List.prefix_rfl, fun _ => rfl⟩
  | cons e s ih =>
    rw [List.cons_append, lstR]
    rcases stp_cases R (s ++ η) u (lstR R (s ++ η) u) e.1 with h | ⟨o, m, -, c, h⟩ <;> rw [h]
    · exact ih
    · exact ⟨ih.1.trans (ins_pre _ _), fun k => absurd (asked_up (List.suffix_append _ _) k) c⟩
theorem lstR_mem_signed (θ : Hist t) (u y) (h : y ∈ lstR R θ u) : R u y.2 = some y.1 ∧ asked θ (.sign u y.2) := by
  induction θ with
  | nil => simp [lstR] at h
  | cons e θ ih =>
    have ih' : y ∈ lstR R θ u → R u y.2 = some y.1 ∧ asked (e :: θ) (.sign u y.2) :=
      fun h => ⟨(ih h).1, asked_up (List.suffix_cons _ _) (ih h).2⟩
    rw [lstR] at h
    rcases stp_cases R θ u (lstR R θ u) e.1 with k | ⟨o, m, a, -, k⟩ <;> rw [k] at h
    · exact ih' h
    · rcases (mem_ins _ _ _).1 h with h | rfl
      · exact ih' h
      · exact ⟨a.2, by rw [asked_cons]; exact Or.inl a.1⟩
theorem lstR_sign_mem (θ : Hist t) {u r m} (c : ¬ cor θ u) (h : asked θ (.sign u m)) (e : R u m = some r) :
    (r, m) ∈ lstR R θ u := by
  obtain ⟨η, a, s⟩ := asked_suf h
  apply (lstR_prefix_mono R s u).1.subset
  have : ¬ cor η u := fun k => c (asked_up (suf_tail s) k)
  simp [lstR, stp, this, mem_ins, e]
theorem lstR_length_le [Finite t.O] [Finite t.M] {θ : Hist t} (u) (hB : Set.ncard {m | asked θ (.sign u m)} ≤ Q u) : (lstR R θ u).length ≤ Q u := by
  refine le_trans ?_ hB
  rw [← List.toFinset_card_of_nodup (R1 R θ u), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (·.2) (fun y hy => (lstR_mem_signed R θ u y (by simpa using hy)).2) fun y hy z hz e => ?_
  have a := (lstR_mem_signed R θ u y (by simpa using hy)).1; have b := (lstR_mem_signed R θ u z (by simpa using hz)).1
  exact Prod.ext (Option.some.inj (a.symm.trans ((congrArg _ e).trans b))) e
end lists

theorem hpl_at (ω : Oq t Q) {l u} (nd : (l u).Nodup) {j : Fin (Q u)} {y} (h : (l u)[j.1]? = some y) :
    hpl ω l u y = ω.1.L u j := ovr_at h fun _ k => Fin.ext (get_inj nd k h)
theorem hpl_eq (ω : Oq t Q) {R} {η f : Hist t} (s : η <:+ f) {u r m} (h : sgd η u m) :
    hpl ω (lstR R f) u (r, m) = hpl ω (lstR R η) u (r, m) := by
  by_cases c : cor η u
  · simp only [hpl, (lstR_prefix_mono _ s u).2 c]
  · refine ovr_congr (fun j => ⟨fun a => ?_, pre_get (lstR_prefix_mono _ s u).1⟩) (fun _ _ => rfl) rfl
    obtain ⟨i, b⟩ := List.getElem?_of_mem (lstR_sign_mem R η c (h.resolve_left c) (lstR_mem_signed R f u _ (List.mem_of_getElem? a)).1)
    rwa [get_inj (R1 _ f u) a (pre_get (lstR_prefix_mono _ s u).1 b)]
theorem phi_inj (f : Hist t) : Injective (phi (Q := Q) A f) := fun ω ω' h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have eR : pq A ω = pq A ω' := (congrArg (pq A) h :)
  have a := congrArg Om.L h1
  have b : hpl ω (lstR (pq A ω) f) = hpl ω' (lstR (pq A ω') f) := (congrArg Ex.Hp h2 :)
  simp only [phi, ← eR] at a b
  refine Prod.ext (Om.ext (congrArg Om.seed h1 :) (congrArg Om.B11 h1 :) (congrArg Om.B9 h1 :)
    (congrArg Om.B12 h1 :) (congrArg Om.H h1 :) (congrArg Om.H8 h1 :) (congrArg Om.Z8 h1 :) (congrArg Om.k1 h1 :) (congrArg Om.k2 h1 :)
    (congrArg Om.p h1 :) (congrArg Om.S h1 :) (congrArg Om.R h1 :) (congrArg Om.V h1 :) ?_)
    (Ex.ext ?_ (congrArg Ex.Zp h2 :) (congrArg Ex.cH h2 :) (congrArg Ex.c8 h2 :))
  · funext u j
    cases k : (lstR (pq A ω) f u)[j.1]? with
    | none => simpa only [k] using congrFun (congrFun a u) j
    | some y => rw [← hpl_at ω (R1 _ f u) k, b, hpl_at ω' (R1 _ f u) k]
  · funext u
    refine ovr_bg (congrFun b u) fun j y k => ?_
    simpa only [k] using congrFun (congrFun a u) j
theorem gen_L (ω : Om t Q) (L : (u : t.U) → Fin (Q u) → t.Dig) {zp rB rH r8 bH b8 hp} (q : Qry t) :
    gen A mk {ω with L := L} zp rB rH r8 bH b8 hp q = gen A mk ω zp rB rH r8 bH b8 hp q := by cases q <;> rfl
theorem phi_ans_ask (ω : Oq t Q) {f θ : Hist t} {q a} (s : (q, a) :: θ <:+ f) :
    ans1 A mk (phi A f ω) θ q = ansL A mk ω θ q := by
  refine (gen_L A mk ω.1 _ q).trans (gen_rel A mk _ q (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun u o m k => ?_)
  refine hpl_eq ω s ?_
  rcases k with k | ⟨-, k⟩
  · exact .inr ((asked_cons _ _ _).2 (.inl k))
  · exact k.imp (asked_up (List.suffix_cons _ _)) (asked_up (List.suffix_cons _ _))
theorem phi_ans_ev (ω : Oq t Q) {f θ : Hist t} {q : Qry t} (s : θ <:+ f) (ev : q.isEval) :
    ans1 A mk (phi A f ω) θ q = ansL A mk ω θ q := by
  refine (gen_L A mk ω.1 _ q).trans (gen_rel A mk _ q (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun u o m k => ?_)
  simp only [stp_ev _ _ _ _ ev]
  rcases k with k | ⟨-, k⟩
  · simp [k, Qry.isEval] at ev
  · exact hpl_eq ω s k
theorem phi_E1 (ω : Oq t Q) (f θ) : E1 A mk (phi A f ω).1 θ ↔ E1 A mk ω.1 θ := Iff.rfl
end HashSigs.OracleWorlds
