import Pingo.Game.Honest.Vault

/-! # Pingo, an honest run: the calls of the public steps -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {α : Type}

/-- What stays fixed in the steps of one signer. -/
structure Ctx (Γ : Family) where
  (g : Table Γ) (bad : Party Γ → Prop) (A : Mat) (part : Finset (Party Γ) → Part) (L : Layout Γ) (j : Place Γ)
/-- How oracles and the vault answer the public steps. -/
def Ctx.rel (X : Ctx Γ) : Rel (Ora Γ ⊕ Act Γ) (Two Ora.Ans Act.Ans) (Vault Γ × Ideal Γ) := fun x y r y' =>
  Can (codeRel X.g X.bad (X.L.S X.j)) (Vault.serve X.A X.part X.L X.j x y.1) y.2 (r, y'.1) y'.2
/-- The digest of a point, and FIPS 204's hash. -/
abbrev digOf (g : Table Γ) (p : Point Γ) : Dig := g (.other (.digest p))
abbrev padOf (g : Table Γ) (pid : Dig) (b : Serial) (i : Party Γ) (sd : Sd) (k : Serial) : Pad 10 := g (.other (.pad pid b i sd k))
abbrev lockOf (g : Table Γ) (vw : Dig) (i : Party Γ) (key : F) : Vec 5 Fq := g (.other (.lock vw i key))
abbrev twistOf (g : Table Γ) (tr : Dig) (b k : Serial) (i : Party Γ) : Γ.tw.W := g (.other (.twist tr b k i))
abbrev hashOf (g : Table Γ) (y : Bytes) : Out := g (.other (.fips y))
variable {X : Ctx Γ} {s t : Vault Γ × Ideal Γ}

theorem gives_ask (o : Ora Γ) : Gives X.rel (call (R := Two Ora.Ans Act.Ans) (.inl o)) s (X.g o) := fun a t =>
  can_call.trans (((gives_oracles (.call o)).map (·, s.1) (a, t.1) t.2).trans (by simp [Prod.ext_iff, and_assoc]))
theorem gives_hash (o : Other Γ) : Gives X.rel (hash o) s (X.g (.other o)) := gives_ask _
theorem gives_dig (p : Point Γ) : Gives X.rel (dig p) s (digOf X.g p) := gives_ask _
theorem gives_fips {p : P α} {v : α} (h : Gives (fix (hashOf X.g)) p () v) : Gives X.rel (fips p) s v :=
  Gives.via (fun _ => gives_hash _) h
theorem gives_on {p : Prog (Ora Γ) Ora.Ans α} {v : α} (h : Gives (fix X.g) p () v) : Gives X.rel (onOracles p) s v :=
  Gives.via (fun _ => gives_ask _) h
theorem can_act {x : Act Γ} {r : x.Ans} :
    Can X.rel (act x) s r t ↔ Can (codeRel X.g X.bad (X.L.S X.j)) (s.1.answer X.A X.part X.L X.j x) s.2 (r, t.1) t.2 := can_call
theorem gives_act {x : Act Γ} {r : x.Ans} (h : Gives (codeRel X.g X.bad (X.L.S X.j)) (s.1.answer X.A X.part X.L X.j x) s.2 (r, s.1)) :
    Gives X.rel (act x) s r := fun a t => can_act.trans ((h _ _).trans (by simp [Prod.ext_iff, and_assoc]))

theorem can_fresh {r : Salt} (h : Can X.rel (act .fresh) s r t) : t = s := by
  obtain ⟨a, h, e⟩ := can_map.1 (can_act.1 h)
  exact Prod.ext (congrArg Prod.snd e) (can_sample.1 h).2
theorem can_start {pid : Dig} {r : Unit} (h : Can X.rel (act (.start pid)) s r t) :
    t.1 = s.1 ∧ t.2 = (s.2.answer X.bad (some (X.L.S X.j)) (.start pid X.L)).2 := by
  obtain ⟨a, h, e⟩ := can_map.1 (can_act.1 h)
  exact ⟨congrArg Prod.snd e, congrArg Prod.snd (can_call.1 h)⟩
theorem gives_result (pid : Dig) :
    Gives X.rel (act (.result pid)) s ((s.2.passed pid X.L (X.L.S X.j)).map (s.2.coins pid X.L, ·)) :=
  gives_act (Gives.map (v := (s.2.passed pid X.L (X.L.S X.j)).map (s.2.coins pid X.L, ·))
    (fun _ _ => can_call.trans (by simp [codeRel, Ideal.answer])) _)
/-- The masked `κ` of place `j` in turn `n`. -/
def kappaOf (T : Tapes Γ) (L : Layout Γ) (x : Part) (pid : Dig) (n j : Place Γ) (t : Fin 128) : ℤ :=
  x.kappa t + value (without j (piecesAt T L (.kappa pid n (L.S j) t)))
theorem gives_kappa (pid : Dig) (n : Place Γ) :
    Gives X.rel (act (.kappa pid n)) s (kappaOf s.2.tapes X.L (X.part (X.L.team n)) pid n X.j) :=
  gives_act (((Gives.every fun _ => gives_pieces _).map _).as
    (congrArg (·, s.1) (funext fun t => by rw [kappaOf, ← (agree_pieces _).without])))
/-- The masked leaf. -/
def leafOf (T : Tapes Γ) (L : Layout Γ) (pid : Dig) (b : Serial) (j : Place Γ) (a : Relation.Leaf → ℤ) (e : Relation.Leaf) : ℤ :=
  a e - e.centre + value (without j (piecesAt T L (.leaf pid b (L.S j) e)))
theorem can_leaf {pid : Dig} {b k : Serial} {r : Dig} (h : Can X.rel (act (.leaf pid b k)) s r t) : t.2 = s.2 ∧ ∃ a : Secret Γ,
    (a.leaf, a.held) ∈ Γ.draws.fix.support ∧ t.1 = s.1.put b k a ∧
    r = digOf X.g (.leaf pid b k (X.L.S X.j) a.salt (leafOf s.2.tapes X.L pid b X.j a.leaf)) := by
  replace h := can_act.1 h
  rw [Vault.answer] at h
  replace h := (Gives.every fun _ => gives_pieces _).seq.1 h
  replace h := can_draw.1 h
  obtain ⟨⟨a, u⟩, ha, h⟩ := h
  replace h := can_draw.1 h
  obtain ⟨salt, -, h⟩ := h
  replace h := can_map.1 h
  obtain ⟨r', h, e⟩ := h
  obtain ⟨e₁, e'⟩ := (gives_ora _ _ _).1 h
  have q : (fun e => a e - e.centre + value (without X.j (seenPieces s.2 X.L X.j (.leaf pid b (X.L.S X.j) e)))) =
    leafOf s.2.tapes X.L pid b X.j a := funext fun e => by rw [leafOf, (agree_pieces _).without]
  rw [q] at e₁
  exact ⟨e', { leaf := a, salt, held := u }, ha, congrArg Prod.snd e, (congrArg Prod.fst e).trans e₁⟩
theorem gives_toss (lst : Dig) :
    Gives X.rel (act (.point lst)) s (Γ.places.point (cellsAt s.2.tapes X.L (.elem (.toss lst))) X.j) :=
  gives_act (((gives_cells _).map _).as (congrArg (·, s.1) ((agree_elem _).point _)))
theorem can_commit {pid : Dig} {b : Serial} {r : Dig} (h : Can X.rel (act (.commit pid b)) s r t) : t.2 = s.2 ∧ ∃ sd,
    t.1 = { s.1 with sd := update s.1.sd b sd } ∧ r = digOf X.g (.commit pid b (X.L.S X.j) sd) := by
  obtain ⟨sd, -, h⟩ := can_draw.1 (can_act.1 h)
  obtain ⟨e, e'⟩ := (((gives_ora _).map _) _ _).1 h
  exact ⟨e', sd, congrArg Prod.snd e, congrArg Prod.fst e⟩
theorem can_cells {pid : Dig} {b k : Serial} {w : Γ.tw.W} {r : Pad 10} {a : Secret Γ} (ha : s.1.att b k = some a)
    (h : Can X.rel (act (.cells pid b k w)) s r t) : t.2 = s.2 ∧ ∃ y u,
    (y, u) ∈ (Γ.draws.commit X.A (X.part (X.L.team b)) w a.leaf a.held).support ∧ t.1 = s.1.put b k { a with nonce := y, held := u } ∧
    r = JointTest.cells (image X.A (JointTest.parts y)) + padOf X.g pid b (X.L.S X.j) (s.1.sd b) k := by
  replace h := can_act.1 h
  rw [Vault.answer, ha, Option.elim_some] at h
  replace h := can_draw.1 h
  obtain ⟨⟨y, u⟩, hy, h⟩ := h
  replace h := (gives_ora _).seq.1 h
  obtain ⟨e, e'⟩ := can_pure.1 h
  exact ⟨e', y, u, hy, congrArg Prod.snd e, congrArg Prod.fst e⟩
theorem gives_gate (ct : Dig) (i : Party Γ) :
    Gives X.rel (act (.gate ct i)) s (s.2.tapes {X.L.S X.j, i} (.gate ct (X.L.S X.j) i)) :=
  gives_act (((gives_read _ _).as (if_pos (mem_insert_self ..))).map _)
/-- The cover from place `p` to place `j`. -/
def coverOf (g : Table Γ) (T : Tapes Γ) (L : Layout Γ) (ct : Dig) (p j : Place Γ) : Sd :=
  g (.other (.cover ct (L.S p) (L.S j) (T {L.S p, L.S j} (.gate ct (L.S p) (L.S j)))))
theorem gives_reply (ct : Dig) (b : Serial) : Gives X.rel (act (.reply ct b)) s
    (s.1.sd b + ∑ p, if X.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then coverOf X.g s.2.tapes X.L ct p X.j else 0) :=
  gives_act ((Gives.every fun p => Gives.ite (fun _ => ((gives_read _ _).as (if_pos (by simp))).bind (gives_ora _))
    fun _ => .pure _).map _)
theorem can_score {pid : Dig} {b k : Serial} {c : Challenge} {r : Coin.Score} {a : Secret Γ} (ha : s.1.att b k = some a)
    (h : Can X.rel (act (.score pid b k c)) s r t) : t.2 = s.2 ∧ ∃ n u,
    (n, u) ∈ (Γ.draws.score (X.part (X.L.team b)) c a.held).support ∧ t.1 = s.1.put b k { a with held := u, score := n } ∧
    r = Coin.shown n (Coin.mask X.j (bitsAt s.2.tapes X.L pid b k X.j)) := by
  replace h := can_act.1 h
  rw [Vault.answer, ha, Option.elim_some] at h
  replace h := can_draw.1 h
  obtain ⟨⟨n, u⟩, hn, h⟩ := h
  replace h := (gives_bits _ _ _ _).seq.1 h
  obtain ⟨e, e'⟩ := can_pure.1 h
  refine ⟨e', n, u, hn, congrArg Prod.snd e, (congrArg Prod.fst e).trans ?_⟩
  have q l : Coin.bitSum X.j (seen s.2 X.L X.j (.bit pid b k X.j l)) = Coin.bitSum X.j (bitsAt s.2.tapes X.L pid b k X.j l) :=
    congrArg value ((agree_seen (.bit pid b k X.j l)).map Bool.toNat).without
  simp only [Coin.mask, Coin.maskBit, q]
theorem can_proof {n : Name Γ} {P : Relation.Public} {a : Secret Γ} {o : Option Proof} (ha : s.1.att n.b n.k = some a)
    (h : Can X.rel (act (.prove n P)) s o t) : t = s ∧
    o.elim (Fails X.L X.j s.2.tapes (X.part (X.L.team n.b)) n P a) (Proved X.g X.L X.j s.2.tapes (X.part (X.L.team n.b)) n P a) := by
  replace h := can_map.1 (can_act.1 h)
  obtain ⟨o', h, e⟩ := h
  rw [ha, Option.elim_some] at h
  obtain rfl : o = o' := congrArg Prod.fst e
  exact ⟨Prod.ext (congrArg Prod.snd e) (can_prove h).1, (can_prove h).2⟩
/-- The response of place `j` with the part `x` and the nonce `y`. -/
def responseOf (g : Table Γ) (T : Tapes Γ) (L : Layout Γ) (vw : Dig) (b : Serial) (c : Challenge) (j : Place Γ) (x : Part) (y : Nonce) :
    Vec 5 Fq := Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt T L (.mask vw)) (lockOf g vw (L.S j) (keyAt T L vw j))
      (modq (JointTest.parts y).1 + scale c x.share) j
theorem pairAt_comm (T : Tapes Γ) (L : Layout Γ) (c : Cell Γ) (l l' : Place Γ) : pairAt T L c l l' = pairAt T L c l' l := by
  rw [pairAt, pair_comm]; rfl
theorem gives_answer (vw ct : Dig) (b k : Serial) (c : Challenge) (γ : Slot Γ → F) (x : Slot Γ → Item Γ) :
    Gives X.rel (act (.answer vw ct b k c γ x)) s
      (fun p => if Keeps p then some (Scene.partAt s.2.tapes X.L ⟨ct, k, γ, x⟩ vw (Γ.seat X.j b p) X.j) else none,
        if Γ.Active b X.j then some (responseOf X.g s.2.tapes X.L vw b c X.j (X.part (X.L.team b)) ((s.1.att b k).elim 0 (·.nonce)))
        else none) := by
  refine gives_act ?_
  have tail (z : Option (Vec 5 Fq)) : Gives (codeRel X.g X.bad (X.L.S X.j)) (do
      let Δ ← every fun p => (x p).point X.L X.j
      (fun y => ((y, z), s.1)) <$> every fun p => if Keeps p then do
        let key ← cells X.L (.elem (.key vw (X.L.S (Γ.seat X.j b p)))); let blind ← cells X.L (.elem (.blind vw (X.L.S (Γ.seat X.j b p))))
        let pad ← pairs X.L X.j (.elem (.pad vw (X.L.S (Γ.seat X.j b p))))
        pure (some (Seeds.part Γ.places (Γ.seat X.j b p) key blind (across X.j pad) X.j (Folding.total γ Δ)))
      else pure none) s.2
      ((fun p => if Keeps p then some (Scene.partAt s.2.tapes X.L ⟨ct, k, γ, x⟩ vw (Γ.seat X.j b p) X.j) else none, z), s.1) := by
    refine (Gives.every fun p => gives_point _).bind (Gives.map (Gives.every fun p => Gives.ite (fun _ => ?_) fun _ => .pure _) _)
    refine (gives_cells _).bind ((gives_cells _).bind ((gives_pairs _).bind ?_))
    refine Gives.as (Gives.pure _) (congrArg some ?_)
    rw [Scene.partAt, Seeds.part, Seeds.part, pads_across (G := F) _ _ _ (pairAt_comm _ _ (.elem _)),
      ((agree_elem _).other _).point, (agree_elem _).point]
  rw [Vault.answer]
  by_cases e : Γ.Active b X.j
  · rw [if_pos e, if_pos e]
    refine (gives_pairs _).bind ?_
    by_cases e' : X.j ∈ Γ.keepers b
    · refine (if_pos e').symm ▸ (gives_cells _).bind ((gives_ora _).bind ((Gives.pure _).bind (Gives.as (tail _) ?_)))
      unfold responseOf Seeds.response
      rw [pads_across (G := Vec 5 Fq) _ _ _ (pairAt_comm _ _ (.mask vw)), keyAt,
        ← (agree_elem _).without]
    · refine (if_neg e').symm ▸ (Gives.pure _).bind ((Gives.pure _).bind (Gives.as (tail _) ?_))
      unfold responseOf Seeds.response
      rw [pads_across (G := Vec 5 Fq) _ _ _ (pairAt_comm _ _ (.mask vw)), if_neg e', if_neg e']
  · rw [if_neg e, if_neg e]
    exact (Gives.pure _).bind (tail _)
end Pingo.Honest
