import Nunatak.Engine.Keygen.Proof.Sound.Bad
import Nunatak.Engine.Keygen.Proof.Sound.Frame
/-! # What the verifiers' finals and heads say of the tables

The answers that the tables of a run allow (`allowed`), and what an honest verifier's final and digests of a proof say of
them: the first verifier's final is its pair on the chain of the digests that it was sent, and the second verifier's final is
its pair on the chain of the digests that it made from the statement and levels. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yb : Type} (F : Str32 → Name → Yb × KRec G) (c : Party)

/-- The answers that the tables allow to honest party `i`: the oracles' from their table, the records from the honest
pair's table or `F`, and ML-KEM and the pair key with the corrupt party as the game gives them. -/
def allowed (coins : Party → Party → κ.Coins) (i : Party) (vals : Str64 → Name → Option (Yb × KRec G)) (T : Table G κ) :
    (x : PCall G κ) → x.Reply → Prop
  | .oracle x, y => T x = some y
  | .derive p ss s, y => p ≠ c → y = (F ss (.inr s)).2.pair
  | .seed p k s, y => if p = c then ∃ v, vals s (.inr s) = some v ∧ v.2 = y else y = (F k (.inr s)).2
  | .keypair _, _ => True
  | .encaps j ek, y => third i j ≠ c → y = κ.encaps ek (coins i j)
  | .decaps j ct, y => third i j ≠ c → y = κ.decaps (κ.keygen (coins i j)).2 ct
/-- The records of a party's pair keys, by the letter of the piece. -/
def valOf (vals : Str64 → Name → Option (Yb × KRec G)) (d : KRec G) (st : PState G κ) (K : Piece) : KRec G :=
  valAt F c vals d st.keys st.sid (st.roles (lacking K))

/-- The digests `g` are those of the statement `x` and the levels `lv` of proof `p`, under the salt of the key `k`. -/
def Made (T : Table G κ) (s : Str64) (p : Fin 3) (k : Str32) (δ : Str64) (x : Dealt ⊕ ModPair) (lv : Levels G)
    (g : Fin 6 → Str64) : Prop :=
  ∃ salt, (if p = 0 then salt = k else T (.salt k δ) = some salt) ∧ T (.digest salt (.statement s p x)) = some (g 0) ∧
    ∀ j : Fin 5, T (.digest salt (.level s p j.succ (lv j))) = some (g j.succ)
theorem Made.unique {T : Table G κ} {s : Str64} {p : Fin 3} {k : Str32} {δ : Str64} {x : Dealt ⊕ ModPair} {lv : Levels G}
    {g g' : Fin 6 → Str64} (h : Made T s p k δ x lv g) (h' : Made T s p k δ x lv g') : g = g' := by
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain ⟨a', h1', h2', h3'⟩ := h'
  have : a = a' := by
    split_ifs at h1 h1'
    · rw [h1, h1']
    · exact Option.some.inj (h1.symm.trans h1')
  subst this
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact Option.some.inj (h2.symm.trans h2')
  · exact Option.some.inj ((h3 j).symm.trans (h3' j))
/-- The six digests that a body holds. -/
def digestsIn : Option (Body G) → Option (Fin 6 → Str64)
  | some (.digests g) => some g
  | some (.digestsFinal g _) => some g
  | _ => none
/-- The proof, digest of the dealing, statement and levels that a body holds. -/
def stmtIn : Option (Body G) → Option (Fin 3 × Str64 × (Dealt ⊕ ModPair) × Levels G)
  | some (.dealt o lv) => some (0, 0, .inl o, lv)
  | some (.signer δ d lv) => some (1, δ, .inr d, lv)
  | some (.signerFinal δ d lv _) => some (2, δ, .inr d, lv)
  | _ => none
/-- The final that a body holds. -/
def finalIn : Body G → Option (Final G)
  | .final f => some f
  | .digestsFinal _ f => some f
  | .signerFinal _ _ _ f => some f
  | _ => none
/-- The body that a verifier received from the prover of proof `p`. -/
def bodyOf (st : PState G κ) (p : Fin 3) : Option (Body G) := st.got (if p = 2 then 3 else 2) (st.roles p)
/-- `a` is the first verifier's final on the digests `g` that it was sent. -/
def First (T : Table G κ) (s : Str64) (p : Fin 3) (val : Piece → KRec G) (b : Option (Body G)) (g : Fin 6 → Str64)
    (a : Final G) : Prop :=
  digestsIn b = some g ∧ ∃ w pts, Coins T s g w pts ∧ a = (Check.pair₁ G.φ G.nodes (shape p) (uV p val) (lV p val)
    (weightSeq w) (seq ((val (PState.firstPair p)).proof p)) pts, pts 4)
/-- `a` is the second verifier's final on the digests `g` that it made. -/
def Second (T : Table G κ) (s : Str64) (p : Fin 3) (val : Piece → KRec G) (b : Option (Body G)) (g : Fin 6 → Str64)
    (a : Final G) : Prop :=
  ∃ δ x lv, stmtIn b = some (p, δ, x, lv) ∧ Made T s p ((val (PState.secondPair p)).salt p) δ x lv g ∧
    ∃ w pts, Coins T s g w pts ∧ a = (Check.pair₂ G.φ G.nodes (shape p) (vV p val) (l₂Of x) (weightSeq w)
      (fun i => seq (lv i)) ((val (PState.secondPair p)).proof p 0) pts, pts 4)

/-- **Two finals on one chain that pass a false statement** show a call that left a doomed state. -/
theorem esc_of_finals (hE : 2 ^ 16 < Fintype.card G.E) {T : Table G κ} {Own : Str64 → Inst G → Prop} {s : Str64} {p : Fin 3}
    {val₁ val₂ : Piece → KRec G} (ho : Own s (mkInst p val₁ val₂)) {b₁ b₂ : Option (Body G)} {g : Fin 6 → Str64}
    {a₁ a₂ : Final G} (h₁ : First T s p val₁ b₁ g a₁) (h₂ : Second T s p val₂ b₂ g a₂) (hp : Passes a₁ a₂)
    (hh : ∀ δ x lv, stmtIn b₂ = some (p, δ, x, lv) → ¬ (mkInst p val₁ val₂).Holds x) (ω : Starts G) : Esc T ω Own := by
  obtain ⟨-, w, pts, hc, rfl⟩ := h₁
  obtain ⟨δ, x, lv, e, ⟨salt, -, m1, m2⟩, w', pts', hc', rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := hc.unique hc'
  exact esc_of_pass hE ho (x := x) (lv := lv) ⟨salt, m1⟩ (fun k => ⟨salt, m2 k⟩) hc (hh δ x lv e) (fun h => h hp.2) ω

/-! ## The programs of the verifiers -/

variable {F c} {coins : Party → Party → κ.Coins} {i : Party} {vals : Str64 → Name → Option (Yb × KRec G)} {T : Table G κ}
  {st : PState G κ}
theorem ok_values {K : Piece} {y : KRec G} (h : Ok (allowed F c coins i vals T) (st.values K) y) (d : KRec G) :
    y = valOf F c vals d st K := by
  replace h : if st.roles (lacking K) = c then ∃ v, vals st.sid (.inr st.sid) = some v ∧ v.2 = y
      else y = (F (st.keys (st.roles (lacking K))) (.inr st.sid)).2 := ok_kem.1 h
  unfold valOf valAt
  split_ifs at h ⊢
  · obtain ⟨v, e, rfl⟩ := h; simp [e]
  · exact h
theorem Ok.tab {x : Call G κ} {y : x.Reply} (h : Ok (allowed F c coins i vals T) (ask x) y) : T x = some y := ok_ask.1 h
theorem ok_body {τ : (x : PCall G κ) → x.Reply → Prop} {r : ℕ} {j : Party} {b : Body G} :
    Ok τ (st.body r j) b ↔ st.got r j = some b := by
  unfold PState.body; split <;> simp [*, eq_comm]
theorem ok_coinsOf {g : Fin 6 → Str64} {r : (ℕ → G.E) × (Fin 5 → G.E)} (h : Ok (allowed F c coins i vals T) (st.coinsOf g) r) :
    ∃ w, r.1 = weightSeq w ∧ Coins T st.sid g w r.2 := by
  simp only [PState.coinsOf, ok_bind, ok_pure] at h
  obtain ⟨⟨w, pre, z⟩, h0, a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, rfl⟩ := h
  refine ⟨w, rfl, pre, z, h0.tab, fun j => ?_⟩
  fin_cases j
  exacts [⟨a1, h1.tab, rfl⟩, ⟨a2, h2.tab, rfl⟩, ⟨a3, h3.tab, rfl⟩, ⟨a4, h4.tab, rfl⟩, ⟨a5, h5.tab, rfl⟩]
theorem ok_digestsOf {p : Fin 3} {δ : Str64} {x : Dealt ⊕ ModPair} {lv : Levels G} {g : Fin 6 → Str64}
    (h : Ok (allowed F c coins i vals T) (st.digestsOf p δ x lv) g) (d : KRec G) :
    Made T st.sid p ((valOf F c vals d st (PState.secondPair p)).salt p) δ x lv g := by
  simp only [PState.digestsOf, PState.saltOf, ok_bind, ok_pure, ok_ite] at h
  obtain ⟨salt, ⟨y, hy, hs⟩, g0, h0, g1, h1, g2, h2, g3, h3, g4, h4, g5, h5, rfl⟩ := h
  rw [ok_values hy d] at hs
  refine ⟨salt, ?_, h0.tab, fun j => ?_⟩
  · rcases hs with ⟨e, hs⟩ | ⟨e, hs⟩
    · rw [if_pos e]; exact hs.symm
    · rw [if_neg e]; exact hs.tab
  · fin_cases j
    exacts [h1.tab, h2.tab, h3.tab, h4.tab, h5.tab]
theorem ok_final₁ {p : Fin 3} {u l₁ : ℕ → Fq} {g : Fin 6 → Str64} {a : Final G}
    (h : Ok (allowed F c coins i vals T) (st.final₁ p u l₁ g) a) (d : KRec G) :
    ∃ w pts, Coins T st.sid g w pts ∧ a = (Check.pair₁ G.φ G.nodes (shape p) u l₁ (weightSeq w)
      (seq ((valOf F c vals d st (PState.firstPair p)).proof p)) pts, pts 4) := by
  simp only [PState.final₁, PState.streamOf, ok_bind, ok_pure] at h
  obtain ⟨⟨w', pts⟩, hc, _, ⟨y, hy, rfl⟩, rfl⟩ := h
  obtain ⟨w, rfl, hc⟩ := ok_coinsOf hc
  exact ⟨w, pts, hc, by rw [ok_values hy d]⟩
theorem ok_final₂ {p : Fin 3} {v l₂ : ℕ → Fq} {δ : Str64} {x : Dealt ⊕ ModPair} {lv : Levels G} {a : Final G}
    (h : Ok (allowed F c coins i vals T) (st.final₂ p v l₂ δ x lv) a) (d : KRec G) :
    ∃ g, Made T st.sid p ((valOf F c vals d st (PState.secondPair p)).salt p) δ x lv g ∧
      ∃ w pts, Coins T st.sid g w pts ∧ a = (Check.pair₂ G.φ G.nodes (shape p) v l₂ (weightSeq w) (fun i => seq (lv i))
        ((valOf F c vals d st (PState.secondPair p)).proof p 0) pts, pts 4) := by
  simp only [PState.final₂, PState.pvOf, ok_bind, ok_pure] at h
  obtain ⟨g, hg, ⟨w', pts⟩, hc, _, ⟨y, hy, rfl⟩, rfl⟩ := h
  obtain ⟨w, rfl, hc⟩ := ok_coinsOf hc
  exact ⟨g, ok_digestsOf hg d, w, pts, hc, by rw [ok_values hy d]⟩

/-- The program of the first verifier's final of each proof. -/
def firstFin (st : PState G κ) : Fin 3 → PProg G κ (Final G)
  | 0 => st.firstFinal₀
  | 1 => st.dealerFinal₁
  | 2 => st.dealerFinal₂
/-- The program of the second verifier's final of each proof. -/
def secondFin (st : PState G κ) : Fin 3 → PProg G κ (Final G)
  | 0 => st.secondFinal₀
  | 1 => st.secondFinal₁
  | 2 => st.firstFinal₂
theorem ok_firstFin {p : Fin 3} {a : Final G} (h : Ok (allowed F c coins i vals T) (firstFin st p) a) (d : KRec G) :
    ∃ g, First T st.sid p (valOf F c vals d st) (bodyOf st p) g a ∧
      ∀ d', mkInst p (valOf F c vals d st) = mkInst p (valOf F c vals d' st) := by
  fin_cases p
  · simp only [firstFin, PState.firstFinal₀, ok_bind, ok_body] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [PState.digits, PState.dealtOne, ok_bind, ok_pure] at h
      obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, h⟩ := h
      refine ⟨_, ⟨congrArg digestsIn hb, ?_⟩, fun d' => ?_⟩
      · rw [ok_values hy d, ok_values hy' d] at h; exact ok_final₁ h d
      · funext val₂; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkInst, uV, lV, PState.firstPair, ← ok_values hy]
    · simp at h
  · simp only [firstFin, PState.dealerFinal₁, ok_bind, ok_body] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [PState.seedPiece, PState.dealtOne, ok_bind, ok_pure] at h
      obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, h⟩ := h
      refine ⟨_, ⟨congrArg digestsIn hb, ?_⟩, fun d' => ?_⟩
      · rw [ok_values hy d, ok_values hy' d] at h; exact ok_final₁ h d
      · funext val₂; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkInst, uV, lV, PState.firstPair, ← ok_values hy]
    · simp at h
  · simp only [firstFin, PState.dealerFinal₂, ok_bind, ok_body] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [PState.seedPiece, PState.dealtOne, PState.dealtTwoAtD, PState.digits, ok_bind, ok_pure] at h
      obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, _, ⟨y'', hy'', rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, h⟩ := h
      refine ⟨_, ⟨congrArg digestsIn hb, ?_⟩, fun d' => ?_⟩
      · rw [ok_values hy d, ok_values hy' d, ok_values hy'' d, ok_values hz d] at h; exact ok_final₁ h d
      · funext val₂; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkInst, uV, lV, PState.firstPair, ← ok_values hy, ← ok_values hy']
    · simp at h
theorem ok_secondFin {p : Fin 3} {a : Final G} (h : Ok (allowed F c coins i vals T) (secondFin st p) a) (d : KRec G) :
    ∃ g, Second T st.sid p (valOf F c vals d st) (bodyOf st p) g a := by
  fin_cases p <;>
  · simp only [secondFin, PState.secondFinal₀, PState.secondFinal₁, PState.firstFinal₂, ok_bind, ok_body] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [PState.digits, ok_bind, ok_pure] at h
      obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := h
      rw [ok_values hy d] at h
      obtain ⟨g, h⟩ := ok_final₂ h d
      exact ⟨g, _, _, _, congrArg stmtIn hb, h⟩
    · simp at h
theorem ok_myDigests {p : Fin 3} {g : Fin 6 → Str64} (h : Ok (allowed F c coins i vals T) (st.myDigests p) g) (d : KRec G) :
    (st.role = firstRole p ∧ digestsIn (bodyOf st p) = some g) ∨ (st.role ≠ firstRole p ∧ ∃ p' δ x lv,
      stmtIn (bodyOf st p) = some (p', δ, x, lv) ∧
      Made T st.sid p' ((valOf F c vals d st (PState.secondPair p')).salt p') δ x lv g) := by
  fin_cases p <;>
  · simp only [PState.myDigests, ok_ite, ok_bind, ok_body] at h
    rcases h with ⟨e, b, hb, h⟩ | ⟨e, b, hb, h⟩
    · refine .inl ⟨e, ?_⟩
      split at h
      · exact ok_pure.1 h ▸ congrArg digestsIn hb
      · exact ok_pure.1 h ▸ congrArg digestsIn hb
      · simp at h
    · refine .inr ⟨e, ?_⟩
      split at h
      · exact ⟨_, _, _, _, congrArg stmtIn hb, ok_digestsOf h d⟩
      · exact ⟨_, _, _, _, congrArg stmtIn hb, ok_digestsOf h d⟩
      · exact ⟨_, _, _, _, congrArg stmtIn hb, ok_digestsOf h d⟩
      · simp at h

end Nunatak.Engine.Keygen.Sound
