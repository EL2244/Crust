import MoulinProg.OAid
import MoulinProg.OState
/-! The ends of a step of a phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {Q : SP} {V : List Nat} {k : Key} {w : Nat → Fq}

/-- The store after a step that keeps the process; Q' has the new phases. The nonces as, kits ts and values of ns may be gone. -/
structure PhAfter (U : Setup) (Q Q' : SP) (V as ts ns : List Nat) (pub sec pub' sec' : Vec) : Prop where
  hp : pub'.size = pub.size ∧ Bnd pub' 256
  hs : sec'.size = sec.size ∧ Bnd sec' 256
  head : ∀ z, z < 13312 ∨ (104704 ≤ z ∧ z < 104704 + 219168) → rd pub' z = rd pub z
  keys : ∀ z, z < 75040 → rd sec' z = rd sec z
  shown : Shown U Q' V pub'
  left : Rests (U.par Q.hd) as ts ns (word pub 6848) (word pub 6848 + 240000) (sxOf sec) (sxOf sec')
/-- The four ends of a step on the reply y; the byte alive stands at 1184. -/
structure Ends (o : Ops) (U : Setup) (Q : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (t : Nat) (φ : RPhase) (y : Got) (pub sec : Vec) (R : Events → Prop) : Prop where
  complain : ∀ j l (pub' z : Vec), (∀ n, rd z n = 0) → rd sec 1184 = 1 → Mine Q t φ y → phBad o U Q φ y.1 = j :: l → 0 < pub'.size →
    R [.reveal [2 + j.val], .commit ((wr pub' 0 6).toList, z.toList), .reply [j.val] []]
  kill : ∀ (pub' z : Vec), (∀ n, rd z n = 0) → ¬ (rd sec 1184 = 1 ∧ Mine Q t φ y) ∨
      (phBad o U Q φ y.1 = [] ∧ ¬ FitV (Q.at U).f (Q.at U).G y.1.x.com.ents (phLen φ, 0)) → 0 < pub'.size →
    R [.reveal [0], .commit ((wr pub' 0 6).toList, z.toList), .reply [] []]
  /-- the phase ends; a is the new byte alive -/
  quiet : ∀ pub' sec' a, FitV (Q.at U).f (Q.at U).G y.1.x.com.ents (phLen φ, 0) → phEnds o U Q k w φ y.1 →
    a = bit (rd sec 1184 = 1 ∧ Mine Q t φ y) → (a = 1 → phBad o U Q φ y.1 = []) →
    PhAfter U Q { Q with phases := Q.phases.set t { φ with over := true } } V (nonces φ.I) (kitsOf V φ.I) [phNo φ.I] pub (wr sec 1184 a) pub' sec' →
    R [.reveal [0], .commit (pub'.toList, sec'.toList), .reply [] []]
  go : ∀ pub' sec', rd sec 1184 = 1 → Mine Q t φ y → phBad o U Q φ y.1 = [] →
    FitV (Q.at U).f (Q.at U).G y.1.x.com.ents (phLen φ, 0) → ¬ phEnds o U Q k w φ y.1 →
    PhAfter U Q { Q with phases := Q.phases.set t (phAfter o U Q V k w φ y.1) } V [] (if φ.r = 1 then [] else kitsOf V φ.I)
      (if φ.r = 1 then [] else [phNo φ.I]) pub sec pub' sec' →
    let m := outOf (phMsg o U Q V k w φ y.1)
    R [.reveal [1], .reveal m, .commit (pub'.toList, sec'.toList), .reply m []]
/-- A program over H without coins. -/
def Dry {α : Type} : Skel.Prog Bytes Y α → Prop
  | .ret _ => True
  | .ask _ g => ∀ y, Dry (g y)
  | .coin .. => False
theorem Dry.bind {α β : Type} {T : Skel.Prog Bytes Y α} {f : α → Skel.Prog Bytes Y β} (h : Dry T) (g : ∀ a, Dry (f a)) : Dry (T.bind f) := by
  induction T with
  | ret x => exact g x
  | ask x k ih => exact fun y => ih y (h y)
  | coin d k ih => exact h.elim
theorem Dry.map {α β : Type} [Inhabited α] [Inhabited β] (H : Bytes → Y) {T : Skel.Prog Bytes Y α} (f : α → β) (h : Dry T) :
    evalH H (T.map f) = f (evalH H T) := by
  induction T with
  | ret x => rfl
  | ask x k ih => exact ih _ (h _)
  | coin d k ih => exact h.elim
theorem dry_all (l : List Bytes) : Dry (askAll l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact fun y => ih.bind fun _ => trivial
theorem dry_seed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) : Dry (pickSeed E A μ ψ l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact fun y => (dry_all _).bind fun _ => ih.bind fun _ => trivial
theorem pickSeed_congr (E : Env) (A : Mat) (μ : Y) (ψ : List FP) {f g : Nat → Nat → Fq} (h : ∀ a m, m < 1536 → f a m = g a m) (l : List Nat) (n : Nat) :
    pickSeed E A μ ψ ((l.map f).zipIdx n) = pickSeed E A μ ψ ((l.map g).zipIdx n) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zipIdx_cons, pickSeed, ih]
    refine congrArg _ (funext fun y => ?_)
    rw [PB.Tr.pickPts_congr A μ (wt := wShift A (f a) y) (wt' := wShift A (g a) y) fun i j hi hj => by
      unfold wShift; rw [h a _ (by omega)]]
theorem online_eq {cs : List Common} {t : Nat} {φ : RPhase} {y : Got} (hi : Q.i ∈ (Q.at U).G) (hy : (phasePlan U Q φ).Fits y) :
    let w := fun n => wFull (o.E.xa k.ρ) (U.par Q.hd) cs Q.wh (n / 1536) (n % 1536)
    online o U Q cs k t φ y.1 y.2.1 = if ¬ Mine Q t φ y then refuse Q else match phBad o U Q φ y.1 with
      | j :: _ => refuse Q (some j)
      | [] => if FitV (Q.at U).f (Q.at U).G y.1.x.com.ents (phLen φ, 0) then phNext o U Q ((U.par Q.hd).valid cs) k w t φ y.1 else refuse Q := by
  intro w
  have ew : ∀ ψ, evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par Q.hd) cs Q.wh φ.μ ψ φ.I) = picksW o k w φ.μ ψ φ.I := fun ψ => by
    unfold picksOf picksW
    rw [Dry.map _ _ (dry_seed ..), pickSeed_congr (g := fun a m => w (1536 * a + m)) _ _ _ _ fun a m hm => by
      simp only [w]; rw [show (1536 * a + m) / 1536 = a by omega, show (1536 * a + m) % 1536 = m by omega]]
  unfold Spec.online
  unfold phasePlan at hy
  dsimp only
  by_cases c1 : φ.r = 1
  · rw [if_pos c1] at hy
    have es : form o.E Q.out Q.share.sec (.psi φ.I φ.M) = seedOf Q (phNo φ.I) := rfl
    have el : phLen φ = 10 := if_pos c1
    have en : phName φ = .wListed := if_pos c1
    have em : Mine Q t φ y ↔ y.1.x.com.ents Q.i = seedOf Q (phNo φ.I) ∧ y.2.1 = Q.psk.getD t [] := by unfold Mine; rw [if_pos c1]
    rw [if_pos c1]
    by_cases s : y.2.1 = Q.psk.getD t []
    · rw [if_neg (not_not_intro s), echoIn_eq o U _ hy, es, phBad, en, el]
      by_cases m : y.1.x.com.ents Q.i = seedOf Q (phNo φ.I)
      case neg => rw [if_pos m, if_pos fun g => m (em.1 g).1]
      rw [if_neg (not_not_intro m), if_neg (not_not_intro (em.2 ⟨m, s⟩))]
      generalize List.filter _ _ = l
      cases l with
      | cons => rfl
      | nil =>
        refine ite_congr rfl (fun _ => ?_) fun _ => rfl
        have ep : phPicks o U Q k w φ y.1 = evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par Q.hd) cs Q.wh φ.μ
            (valV (Q.at U).G y.1.x.com.ents (10, 0)).p φ.I) := by rw [ew, phPicks, phOpen, el]
        rw [← ep, phNext, phMsg, phAfter, phEnds]
        cases phPicks o U Q k w φ y.1 with
        | none => rw [if_pos ⟨c1, rfl⟩]
        | some L => rw [if_neg (fun g => nomatch g.2)]; simp only [if_pos c1]; rfl
    · rw [if_pos s, if_pos fun g => s (em.1 g).2]
  · rw [if_neg c1] at hy
    have el : phLen φ = φ.picks.length := if_neg c1
    have en : phName φ = .gv φ.picks := if_neg c1
    have em : Mine Q t φ y ↔ y.1.x.com.ents Q.i = φ.sent := by unfold Mine; rw [if_neg c1]
    rw [if_neg c1, echoIn_eq o U _ hy, phBad, en, el]
    by_cases m : y.1.x.com.ents Q.i = φ.sent
    case neg => rw [if_pos m, if_pos fun g => m (em.1 g)]
    rw [if_neg (not_not_intro m), if_neg (not_not_intro (em.2 m))]
    generalize List.filter _ _ = l
    cases l with
    | cons => rfl
    | nil =>
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      rw [phNext, if_neg fun g => c1 g.1, phMsg, phAfter, phOpen, el]
      simp only [if_neg c1]; rfl
theorem phase_mem {I : List Nat} (h : Shape I) : 1024 + phNo I ∈ I := by
  obtain ⟨-, a, -, b, -⟩ := h
  have : 1024 + phNo I = I.getLastD 0 := by unfold phNo; omega
  rw [this]
  cases I with
  | nil => simp at a
  | cons x l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
theorem kits_at {V I : List Nat} {u : Nat} (h : u ∈ kitsOf V I) (hI : Shape I) : ∃ j, j < 3 ∧ V[3 * phNo I + j]? = some u := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h
  have l : (nonces I).length ≤ 3 := by have := hI.2.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega
  rw [kitsOf, List.getElem?_take] at hj
  split at hj
  · exact ⟨j, by omega, by rwa [List.getElem?_drop] at hj⟩
  · cases hj
theorem rising_inj {V : List Nat} (h : V.Pairwise (· < ·)) {a b u : Nat} (x : V[a]? = some u) (y : V[b]? = some u) : a = b := by
  obtain ⟨ha, ea⟩ := List.getElem?_eq_some_iff.1 x
  obtain ⟨hb, eb⟩ := List.getElem?_eq_some_iff.1 y
  have g := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy a b with c | c | c
  · have := g a b ha hb c; omega
  · exact c
  · have := g b a hb ha c; omega
theorem mem_set' {α : Type} {l : List α} {t : Nat} {a b c : α} (h : l[t]? = some a) (m : c ∈ l.set t b) :
    c = b ∨ ∃ s, s ≠ t ∧ l[s]? = some c := by
  obtain ⟨s, hs⟩ := List.getElem?_of_mem m
  by_cases e : t = s
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at hs
    exact .inl (Option.some.inj hs).symm
  · rw [List.getElem?_set_ne e] at hs
    exact .inr ⟨s, fun g => e g.symm, hs⟩
/-- A live process after a step that sets phase t to φ' and the unused items to un. -/
theorem ready_set {rid : Y} {pub sec pub' sec' : Vec} {t : Nat} {φ φ' : RPhase} {cs : List Common} {as ts ns un : List Nat}
    (h : Ready o U Q rid pub sec 75040) (ok : (U.par Q.hd).Ok) (sz : Sizes U Q pub sec) (hc : Q.cs = some cs) (hφ : Q.phases[t]? = some φ ∧ φ.over = false)
    (hI : φ'.I = φ.I ∧ (φ'.over = false → φ.r < φ'.r))
    (hu : ∀ c ∈ un, c ∈ Q.unused ∨ (c < 1024 ∧ c % 32 ∈ nonces φ.I))
    (ha : ∀ a ∈ as, a ∈ nonces φ.I ∧ φ'.over = true ∧ ∀ c ∈ un, c < 1024 → c % 32 ≠ a)
    (ht : (∀ u ∈ ts, u ∈ kitsOf ((U.par Q.hd).valid cs) φ.I) ∧ (∀ n ∈ ns, n = phNo φ.I) ∧ ((ts = [] ∧ ns = []) ∨ φ'.over = true ∨ φ'.r = 3))
    (a : PhAfter U Q { Q with phases := Q.phases.set t φ', unused := un } ((U.par Q.hd).valid cs) as ts ns pub sec pub' sec') :
    Ready o U { Q with phases := Q.phases.set t φ', unused := un } rid pub' sec' 75040 := by
  obtain ⟨b, cs', k, e1, e2, e3, sh, hw, hx⟩ := h.batch
  cases hc.symm.trans e1
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := sz
  have ap := sh.apart
  have mφ := List.mem_of_getElem? hφ.1
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := ap.shape φ mφ
  have cnt := sh.count z1
  have bp := batch_places ok b
  have q4 : ∀ {n}, n < min 24 (((U.par Q.hd).valid cs).length / 3) → n < 24 := fun g => by omega
  have tv : ∀ u ∈ kitsOf ((U.par Q.hd).valid cs) φ.I, u < (U.par Q.hd).T := fun u hu =>
    sh.valid.2.2 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  obtain ⟨s1, s2, s3, s4⟩ := a.left.stay ok b (fun x hx => p3 x (ha x hx).1) (fun u hu => tv u (ht.1 u hu))
    (fun n hn => by rw [ht.2.1 n hn]; exact q4 p2) (by omega)
  have hs : 75040 ≤ sec.size := by omega
  have hs' : 75040 ≤ sec'.size := by rw [a.hs.1]; exact hs
  refine ⟨⟨b, cs, k, e1, e2, e3, a.shown, hw.keep a.hp.1 fun z _ _ => a.head z (.inr (by omega)), fun n hn => ?_⟩, h.priv, fun x hx => ?_,
    ⟨h.sums.1.trans List.length_set.symm, fun s ψ hψ ov r1 => ?_⟩⟩
  · have g : (1024 + n ∈ Q.unused ∨ ∃ φ ∈ Q.phases, φ.over = false ∧ φ.r < 3 ∧ phNo φ.I = n) ∧ n < 24 ∧
        ((ts = [] ∧ ns = []) ∨ n ≠ phNo φ.I) := by
      rcases hn with hn | ⟨ψ, m, ov, r3, en⟩
      · have m := (hu _ hn).resolve_right (by omega)
        exact ⟨.inl m, q4 (by have := ap.range _ m; omega), .inr fun e => p6 _ (phase_mem p1) (e ▸ m)⟩
      · rcases mem_set' hφ.1 m with rfl | ⟨s, ne, hs⟩
        · rw [hI.1] at en
          refine ⟨.inr ⟨φ, mφ, hφ.2, by have := hI.2 ov; omega, en⟩, en ▸ q4 p2, .inl ?_⟩
          rcases ht.2.2 with g | g | g
          · exact g
          · rw [ov] at g; cases g
          · omega
        · have mψ := List.mem_of_getElem? hs
          exact ⟨.inr ⟨ψ, mψ, ov, r3, en⟩, en ▸ q4 (ap.shape ψ mψ).2.1, .inr (en ▸ (ap.two s t ψ φ hs hφ.1 ne).1)⟩
    obtain ⟨x1, x2⟩ := hx n g.1
    refine ⟨(att_sx (P := Q) hs').2.2.2 (s3 n g.2.1 (fun c => ?_) ((att_sx hs).2.2.1 x1)), fun j u hj hu' =>
      (att_sx (P := Q) hs').2.1.2 (s2 u (sh.valid.2.2 u (List.mem_of_getElem? hu')) (fun c => ?_) ((att_sx hs).2.1.1 (x2 j u hj hu')))⟩
    · rcases g.2.2 with e | e
      · rw [e.2] at c; cases c
      · exact e (ht.2.1 n c)
    · rcases g.2.2 with e | e
      · rw [e.1] at c; cases c
      · obtain ⟨i, hi, ei⟩ := kits_at (ht.1 u c) p1
        have := rising_inj sh.valid.2.1 hu' ei
        omega
  · have g : ((∃ c ∈ Q.unused, c < 1024 ∧ c % 32 = x) ∨ ∃ φ ∈ Q.phases, φ.over = false ∧ x ∈ nonces φ.I) ∧ x < Q.hd.K ∧ x ∉ as := by
      rcases hx with ⟨c, m, c1, c2⟩ | ⟨ψ, m, ov, mx⟩
      · have na : x ∉ as := fun g => (ha x g).2.2 c m c1 c2
        rcases hu c m with g | g
        · exact ⟨.inl ⟨c, g, c1, c2⟩, by have := ap.range c g; omega, na⟩
        · exact ⟨.inr ⟨φ, mφ, hφ.2, c2 ▸ g.2⟩, p3 x (c2 ▸ g.2), na⟩
      · rcases mem_set' hφ.1 m with rfl | ⟨s, ne, hs⟩
        · rw [hI.1] at mx
          exact ⟨.inr ⟨φ, mφ, hφ.2, mx⟩, p3 x mx, fun g => by have := (ha x g).2.1; rw [ov] at this; cases this⟩
        · have mψ := List.mem_of_getElem? hs
          exact ⟨.inr ⟨ψ, mψ, ov, mx⟩, (ap.shape ψ mψ).2.2.1 x mx, fun g => (ap.two s t ψ φ hs hφ.1 ne).2 ov hφ.2 x mx (ha x g).1⟩
    exact (att_sx (U := U) (P := Q) hs').1.2 (s1 x g.2.1 g.2.2 ((att_sx (U := U) hs).1.1 (h.atts x g.1)))
  · dsimp only at hψ ⊢
    by_cases e : t = s
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hφ.1).1] at hψ
      cases hψ
      have := hI.2 ov
      omega
    · rw [List.getElem?_set_ne e] at hψ
      obtain ⟨y1, y2⟩ := h.sums.2 s ψ hψ ov r1
      have l : s < 24 := by
        have := (List.getElem?_eq_some_iff.1 hψ).1
        rw [sh.phases.1] at this
        omega
      refine ⟨y1, y2.keep a.hs.1 fun z u v => ?_⟩
      rw [y1] at v
      have := s4 (z - 75040) (by omega) (.inl (by omega))
      rwa [rd_sxOf, rd_sxOf, show 75040 + (z - 75040) = z by omega] at this
theorem PhAfter.room {Q' : SP} {as ts ns : List Nat} {pub sec pub' sec' : Vec} (a : PhAfter U Q Q' V as ts ns pub sec pub' sec') (ok : (U.par Q.hd).Ok)
    (hb : Q.hd.kind = .batch) (sz : Sizes U Q pub sec) (ha : ∀ a ∈ as, a < Q.hd.K) (ht : ∀ u ∈ ts, u < (U.par Q.hd).T) (hn : ∀ n ∈ ns, n < 24) :
    ∀ z, 75040 + outEnd (U.par Q.hd) ≤ z → z < 75040 + word pub 6848 ∨ 315040 + word pub 6848 ≤ z → rd sec' z = rd sec z := by
  intro z h1 h2
  have s := (a.left.stay ok hb ha ht hn (by have := sz.2.2.2.2.1; omega)).2.2.2 (z - 75040) (by omega) (by omega)
  rwa [rd_sxOf, rd_sxOf, show 75040 + (z - 75040) = z by omega] at s
/-- The byte alive is written. -/
theorem St4.alive {size plan first next : Lang.Proc} {E : Engine (fun _ => True) size plan first next} {W : Num → Com} {pub sec : Vec} {a : Nat}
    (h : St4 E W U Q pub sec) (ha : a < 256) : St4 E W U Q pub (wr sec 1184 a) := by
  have b := h.base
  have s := b.size
  have c := h.clean
  refine ⟨⟨b.adm, ⟨s.1, by rw [size_wr]; exact s.2⟩, ⟨b.bnd.1, b.bnd.2.wr ha⟩, ?_, b.task, b.head, b.nonce, b.key⟩, h.four, ?_, h.batch⟩
  · exact b.hdr.keep ⟨b.hdr.size, b.hdr.bnd⟩ (fun _ _ _ _ _ _ => rfl) ⟨rfl, b.hdr.bpx⟩
      ⟨by rw [size_sxOf (by rw [size_wr]; exact s.2), size_sxOf s.2, size_wr], (b.bnd.2.wr ha).slice⟩
  · exact c.keep (.inr h.four) (.inr h.four) ⟨rfl, rfl⟩ fun n hn => rd_wr_ne (by omega)
end Threshold.JPf
