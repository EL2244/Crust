import LedgerRules.DeviceEndTheorem
import LedgerRules.SafeRow
import LedgerRules.DevicePermit
/-! The device under either-order rows (E, HU) and the ends on words: a row under an honest token key tk was pressed, or stands on a word that this device never signed. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {R : ChainCircuits.Reads W} {F : Fam o P Hs} {A : Table W} {d : Nat} {KL : Nat → W → W × W} {al : Nat}
theorem Rel.Ok.run {ρ : Rel R} (k : ρ.Ok F A d) (on : ∀ k, P.off k = false) : (∃ Au ck s out, ChainCircuits.sign o (F.at' ρ.t) Au ck s ρ.F.q = some out ∧ Au.au o s = ρ.c.avk o d ρ.sd) ∧
    ∀ y ∈ ρ.r.1.2.1, ρ.F.q.tau = none ∧ y = (ρ.c.key, ρ.F.q.msg o P) := press_run (Q := F.p ρ.t) on (pressL_inv _ _ _ _ _ ((F.ok ρ.t).on _) (DefaultFormat.press_inv k.facts.2).1).1
variable (o P d) in
/-- release ρ did the act that she meant, from the account of x, and lists its note -/
def Rel.Pressed (Cr : W → W → Got W → Prop) (b : Body W) (x : HN W) (ρ : Rel R) : Prop := ρ.Did o P d Cr b ∧ ρ.M.src = x.1.au ∧ x.2 ∈ ρ.F.q.acts true
variable (o P Hs d) in
/-- under a shown nullifier max(1, t) places have a row under their tk on a cell z, and Q z holds -/
def Rowed (Row : SPub W U → W → Prop) (J : Nat) (ch : List (Blk W × List (Mt W))) (N : List (HN W × Quo W)) (Q : Body W → HN W → SPub W U → Prop) : Prop :=
  ∀ b ∈ Safe.bodies (ch.map (·.1)), ∀ x ∈ N, x.1.2.cm o ∈ leafs o ch → ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → MetL x.2 fun k => ∃ z, Row z k.2 ∧ Q b x.1 z
/-- dev_words for a row signer: any node whose end gives WitClean under SgR -/
theorem dev_rows {wide Row D D2 J ch N s ms} {I : List (Enr W)} {L : List (Rel R)} (la : Lawful o A) (ti : TiedBase F A d al) (ok : ∀ ρ ∈ L, ρ.Ok F A d ∧ Small ρ.c) (io : ∀ e ∈ I, e.Ok o A KL)
    (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) (k : finC o d I L ++ relC F d (Safe.bodies (ch.map (·.1))) J N L ⊆ D) (hJ : P.x ch.length < J)
    (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (fr : Safe.Fresh ch) (w : WitClean F (SgR o P d wide Row D) ch D D2) :
    (Screened o P Hs d (Kept F A J ch ms) (fun _ => True) J ch N L ∧ More F A d KL al (fun _ => True) J ch N I L) ∧
    Rowed o P Hs Row J ch N fun b x z => ∀ ρ ∈ L, ρ.r.1.2.1 ≠ [] → ∀ j, May wide ρ.F.q j → ρ.F.q.hd.spub o P j = z → ρ.Pressed o P d (Kept F A J ch ms) b x := by
  have v := dev_words (ms := ms) la ti ok io nt k hJ cs fr (w.weak (Sg' := SgQ o d 1 (fun _ => True) D) fun _ h p a b => (h p a b).imp fun _ _ => trivial)
  have c : Cx o P D := w.elim fun _ w => w.1
  have k := (append_subset.1 (append_subset.1 k).2).1
  have n := fun x m => append_subset.1 fun _ q => k (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  have rn : ∀ ρ ∈ L, Ran o P D (ρ.c.avk o d ρ.sd, ρ.F.q) ∧ ρ.F.q.cells ≠ [] := fun ρ m => by
    obtain ⟨_, _, _, _, s, e⟩ := ((ok ρ m).1.run c.ok.on).1
    exact ⟨e ▸ c.ran (N := F.N ρ.t) (cx c ρ.t) s fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, e ▸ q⟩)), sign_some (F.ok _) s⟩
  refine ⟨v, fun b hb x m l g mg e => ?_⟩
  obtain ⟨lo, hi, sg, u⟩ := (w.words (Hn := N.map (·.1)) (Lg := L.map fun ρ => (ρ.c.avk o d ρ.sd, ρ.F.q)) (forall_mem_map.2 fun x m => ⟨(nt x m).1, (n x m).1⟩) (forall_mem_map.2 fun ρ m => (rn ρ m).1) hJ).theft _ (mem_map_of_mem m) l b hb g mg e
  refine (sg _ (n x m).2 (nt x m).2).imp fun _ ⟨z, r, h⟩ => ⟨z, r, fun ρ mr p j y e => ?_⟩
  have := u _ (mem_map_of_mem mr) (((ok ρ mr).1.run c.ok.on).2 _ (head_mem p)).1 (h _ j ⟨⟨_, (rn ρ mr).1.1⟩, (rn ρ mr).2⟩ y e).symm
  have did := ((v.1 b hb).1 ρ mr (by rw [show ρ.F.q.hd = _ from this.2.1.hd])).1.1
  exact ⟨did, did.1.1.symm.trans this.1, this.2.2⟩
end
open LedgerRules.ChainCircuits.SingleDevice TransparentLane
variable {ρ : Type} (E : Box ρ) {o : Ops W4} {P Hs} (F : Fam o P Hs) (A : Table W4) (d : Nat) {R : ChainCircuits.Reads W4}
/-- one row that left: the release that permits it, its branch, the extra words -/
structure Row1 (R : ChainCircuits.Reads W4) where
  rel : Rel R
  b : Branch W4
  x : Xq
variable (o) in
def Row1.seed (σ : Row1 R) : W4 := σ.rel.c.seed o σ.rel.sd
variable (o) in
def Row1.st (σ : Row1 R) : Stm := E.stm o σ.b (σ.seed o) σ.rel.F.q σ.x
structure Row1.Ok (σ : Row1 R) : Prop where
  ok : σ.rel.Ok F A d
  one : σ.rel.r.1.2.1 ≠ []
  br : σ.rel.T.at? σ.rel.F.q.hd.branch = some σ.b
  fits : E.fits σ.b σ.rel.c σ.rel.F.q σ.x = true
  src : σ.rel.c.avk o d σ.rel.sd = σ.rel.M.src
variable {E F A d} {nt : Prim} {c : Cf W4 Bytes} {KL occ} {seed al : Nat}
variable (o F A d nt c KL occ seed) in
/-- y is the release of a press under a payment that she means, with its one permit -/
def Permit (T' : Table W4) (t : Nat) (who : List (Mean W4)) (act : SingleDevice.Act) (b : Branch W4) (a : SingleDevice.Ask) (ls : List ((Nat × Nat) × Bytes)) (y : Rel (TransparentLane.reads c)) : Prop := (y.Ok F A d ∧ y.r.1.2.1 ≠ [] ∧ y.T.at? y.F.q.hd.branch = some b ∧ y.c.avk o d y.sd = y.M.src) ∧
  (y.t, y.sd, y.who, y.cards) = (t, acctSeed nt seed, who, []) ∧ ∃ M L g l, act = .pay M L g ∧ a = .press y.c y.en y.ys y.F.q l ∧ y.M = { M with lane := y.F.q.hd.lane } ∧
    release nt o T' KL c occ seed act y.F.q.hd.branch a = some (.sigs y.r.1.2.1 ls) ∧ ∀ w ∈ g, w ∈ y.names o
/-- never under the host's one-time key avk' -/
theorem Permit.tau {T' t who act b a ls y} (h : Permit o F A d nt c KL occ seed T' t who act b a ls y) : y.F.q.tau = none := ((h.1.1.run (F.ok 0).on).2 _ (head_mem h.1.2.1)).1
section
variable {T' : Table W4} {t br} {who : List (Mean W4)} (ti : TiedBase F A d al) (s : T'.rows ⊆ A.rows) (bt : (F.at' t).branch = br) (hm : ∀ m ∈ who, Mean.Z m ∈ all A.tab ∧ m.Z.s.has m.j = true)
include ti s bt hm
theorem permit {act b a p ls} (hb : b ∈ T'.at? br) (u : release nt o T' KL c occ seed act br a = some (.sigs [p] ls)) : ∃ y, Permit o F A d nt c KL occ seed T' t who act b a ls y := by
  obtain ⟨_, _, ⟨M, L, g, _, _, _, _, l, _, rfl, rfl, rfl, pl, cs, _⟩ | ⟨_, _, _, _, _, _, _, ⟨⟩, _⟩⟩ := release_sigs u
  obtain ⟨y, k1, k2, k3, _, k4⟩ := rel_of u ti s bt hm
  simp only [Prod.mk.injEq] at k2; obtain ⟨rfl, e1, rfl, rfl, rfl, rfl, e2, e3, rfl, e4⟩ := k2
  exact ⟨y, ⟨k1, by rw [e2]; nofun, k3.1 ▸ hb, by rw [e1, e3, ← (ti b (s (mem_of_find?_eq_some (Option.filter_eq_some_iff.1 hb).1))).2.1]; exact pay_src hb pl cs⟩, by rw [e1, e4], M, L, g, l, rfl, rfl, e3, e2 ▸ u, k4⟩
/-- a row leaves under a permit; it is Sign or the one-row signing on the words st -/
theorem row_of {dr act a xr r ls} (h : releaseE E nt o T' KL c occ seed dr act br a = some (.row xr r ls)) :
    ∃ σ : Row1 (TransparentLane.reads c), σ.Ok E F A d ∧ (xr, r) = E.reply o σ.b (σ.seed o) dr σ.rel.F.q σ.x ∧ Permit o F A d nt c KL occ seed T' t who act σ.b a.base ls σ.rel := by
  obtain ⟨k, en, ys, q, l, x, rfl, b, hb, ⟨f, -⟩, ⟨p, u⟩, e⟩ := release_E h
  obtain ⟨y, g⟩ := permit ti s bt hm hb u; obtain ⟨_, _, _, _, _, ⟨⟩, _⟩ := g.2.2
  exact ⟨⟨y, b, x⟩, ⟨g.1.1, g.1.2.1, g.1.2.2.1, f, g.1.2.2.2⟩, by rw [Row1.seed, show y.sd = _ from congrArg (·.2.1) g.2.1]; exact e, g⟩
/-- HU: so does (u, row); its label is the recursive design's item of cell 0, the head of the request -/
theorem hu_of {dr act a u r ls} (h : releaseE E nt o T' KL c occ seed dr act br a = some (.hu u r ls)) : ∃ b x y, Permit o F A d nt c KL occ seed T' t who act b a.base ls y ∧ (E.fitsU b x = true ∧ dr ≠ .z) ∧
    (u, r) = E.replyU o b (y.c.seed o y.sd) dr y.F.q x ∧ (E.stmU o b (y.c.seed o y.sd) y.F.q x).2 = itemS (val o) (y.F.q.hd.spub o P 0) := by
  obtain ⟨k, en, ys, q, l, x, rfl, b, hb, f, ⟨p, u⟩, e⟩ := release_U h
  obtain ⟨y, g⟩ := permit ti s bt hm hb u; obtain ⟨_, _, _, _, _, ⟨⟩, _⟩ := g.2.2; have a := (Option.filter_eq_some_iff.1 g.1.2.2.1).1
  exact ⟨b, x, y, g, f.imp_right bne_iff_ne.1, by rw [show y.sd = _ from congrArg (·.2.1) g.2.1]; exact e, by rw [Box.stmU, (g.1.1.rows _ (mem_of_find?_eq_some a) (by simpa using find?_some a)).1]; rfl⟩
end
/-- The end under HU: a record on the item of z under a member's tk: every permit with this label was pressed -/
theorem hu_end {wide Row J ch N Cr D} {L : List (Rel R)} (c : Cx o P D) (ok : ∀ y ∈ L, y.Ok F A d ∧ factC o (.s (y.F.q.hd.spub o P 0)) ⊆ D) (k : ∀ z e, Row z e → factC o (.s z) ⊆ D)
    (h : Rowed o P Hs Row J ch N fun b x z => ∀ ρ ∈ L, ρ.r.1.2.1 ≠ [] → ∀ j, May wide ρ.F.q j → ρ.F.q.hd.spub o P j = z → ρ.Pressed o P d Cr b x) :
    Rowed o P Hs Row J ch N fun b x z => ∀ y ∈ L, y.r.1.2.1 ≠ [] → itemS (val o) (y.F.q.hd.spub o P 0) = itemS (val o) z → y.Pressed o P d Cr b x := fun b hb x m l g mg e => (h b hb x m l g mg e).imp fun _ ⟨z, r, u⟩ => ⟨z, r, fun y n p q => by
  have w := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (ok y n).1.wh).1; obtain ⟨_, _, _, _, s, _⟩ := ((ok y n).1.run c.ok.on).1; have := length_pos_iff.2 (sign_some (F.ok _) s)
  have v := (c.nc.args ((ok y n).2 (.head _)) (k _ _ r (.head _)) q).2; simp only [cons.injEq, and_true] at v
  exact u y n p 0 (by cases wide <;> simp [May, SReq.hi, w, this]) (by cases z; exact (SPub.mk.injEq ..).mpr ⟨v.1, c.num.n v.2.2.1, v.2.1, v.2.2.2⟩)⟩
/-- the cell lies in the request, and is its head under a file that spreads no quorum; the word is that of the cell; the card fixes the mode -/
theorem Row1.Ok.spec {σ : Row1 R} (h : σ.Ok E F A d) : let q := σ.rel.F.q; let z := q.hd.spub o P σ.x.j; let t := σ.st E o
    (May true q σ.x.j ∧ (σ.b.tmax ≤ σ.b.r → May false q σ.x.j)) ∧ (t.s = E.s o q.hd.branch z ∧ t.c' = blind t.c σ.x.al (E.tk o (σ.seed o))) ∧ (σ.b.au = .e ∧ σ.x.cid = E.cid q.hd.branch) ∧
    (σ.rel.c.single = true ∧ σ.x.more = none ∧ t.c = E.c0 o q.hd.branch z ∨ σ.rel.c.single = false ∧ σ.x.more = some (E.bd, t.c)) := by
  obtain ⟨a, ok⟩ := Option.filter_eq_some_iff.1 h.br
  have e : σ.b.par.branch = σ.rel.F.q.hd.branch := by simpa using find?_some a
  have p := (h.ok.rows _ (mem_of_find?_eq_some a) e).1
  obtain ⟨B, u, v, -⟩ := pressK_iff.1 h.ok.facts.1
  rw [Table.dev, find?_map] at u; erw [a] at u; cases u
  obtain ⟨_, _, _, _, s, _⟩ := (h.ok.run (F.ok 0).on).1; have := length_pos_iff.2 (sign_some (F.ok _) s)
  have f := h.fits
  simp only [Box.fits, Bool.and_eq_true, beq_iff_eq, e] at f
  simp only [Bool.and_eq_true] at v
  have v : σ.b.row.fits σ.rel.c σ.rel.F.q = true := (Bool.or_eq_true_iff.1 v.1.1.2).resolve_left (Bool.eq_false_iff.1 (σ.b.on _))
  simp only [BrRow.fits, Card.fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at v; dsimp only [Branch.row] at v
  refine ⟨?_, ⟨by simp only [Row1.st, Box.stm, e]; rw [p]; rfl, rfl⟩, f.1.1.1, ?_⟩
  · have g := f.1.2; simp only [May, SReq.hi] at v ⊢; split at g <;> simp at g ⊢
    · exact ⟨⟨by omega, Nat.lt_of_mul_lt_mul_left (a := σ.b.r) (by omega)⟩, by omega⟩
    · omega
  · have g := f.2; simp only [Row1.st, Box.stm, e]; split at g <;> simp_all; exacts [rfl, Prod.ext g.2 rfl]
/-- The end under E. G: all rows that left; S: the word of a cell, one to one on the cells at hand. A row on S z under a member's tk: every row that left on this word was pressed. -/
theorem rows_end {wide Row J ch N Cr} {L : List (Rel R)} {G : List (Row1 R)} {S : SPub W4 U → W4} (g : ∀ σ ∈ G, σ.Ok E F A d ∧ σ.rel ∈ L ∧ (wide = false → σ.b.tmax ≤ σ.b.r) ∧
    ∀ z k, Row z k → E.s o σ.rel.F.q.hd.branch (σ.rel.F.q.hd.spub o P σ.x.j) = S z → σ.rel.F.q.hd.spub o P σ.x.j = z)
    (h : Rowed o P Hs Row J ch N fun b x z => ∀ ρ ∈ L, ρ.r.1.2.1 ≠ [] → ∀ j, May wide ρ.F.q j → ρ.F.q.hd.spub o P j = z → ρ.Pressed o P d Cr b x) :
    Rowed o P Hs Row J ch N fun b x z => ∀ σ ∈ G, (σ.st E o).s = S z → σ.rel.Pressed o P d Cr b x := fun b hb x m l y my e => (h b hb x m l y my e).imp fun _ ⟨z, r, u⟩ => ⟨z, r, fun σ n q =>
  have ⟨k, a, w, i⟩ := g σ n; have s := k.spec; u _ a k.one _ (by cases wide; exacts [s.1.2 (w rfl), s.1.1]) (i z _ r (s.2.1.1.symm.trans q))⟩
variable (E o d) in
/-- whole_E's log: a run is keyed by its tk -/
def honE (N : List (HN W4 × Quo W4)) (G : List (Row1 R)) : Hon W4 := ⟨N, G.map fun σ => ((σ.rel.t, E.tk o (σ.seed o)), σ.rel.c.avk o d σ.rel.sd, σ.rel.F.q)⟩
theorem honE_ok {N} {G : List (Row1 R)} (g : ∀ σ ∈ G, σ.Ok E F A d) (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) : (honE E o d N G).Ok d F :=
  ⟨nt, forall_mem_map.2 fun σ m => ((g σ m).ok.run (F.ok 0).on).1⟩
attribute [local irreducible] Box.s Box.tk Row1.st Hd.spub consents Card.avk in
/-- SafeE's two cases on this log: a row left under consent to this body, from this account; or no row under tk left on the word -/
theorem pressed {N k au b n w} {G : List (Row1 R)} {S : SPub W4 U → W4} (g : ∀ σ ∈ G, σ.Ok E F A d ∧ σ.b.tmax ≤ σ.b.r ∧ E.s o σ.rel.F.q.hd.branch = S)
    (h : (∃ r ∈ (honE E o d N G).runs, r.1.2 = k ∧ r.2.1 = au ∧ Agree o P b r.2.2 ∧ n ∈ r.2.2.acts true) ∨ ∀ r ∈ (honE E o d N G).runs, r.1.2 = k → r.2.2.tau = none → S (r.2.2.hd.spub o P r.2.2.lo) ≠ w) :
    (∃ σ ∈ G, E.tk o (σ.seed o) = k ∧ consents σ.rel.M σ.rel.r.2 = true ∧ σ.rel.M.src = au ∧ Agree o P b σ.rel.F.q ∧ n ∈ σ.rel.F.q.acts true) ∨ ∀ σ ∈ G, E.tk o (σ.seed o) = k → (σ.st E o).s ≠ w :=
  h.imp (fun ⟨_, u, a⟩ => by obtain ⟨σ, m, rfl⟩ := mem_map.1 u; exact ⟨σ, m, a.1, (g σ m).1.ok.yes, (g σ m).1.src.symm.trans a.2.1, a.2.2⟩) fun h σ m e => by
    obtain ⟨k, a, z⟩ := g σ m; have s := k.spec
    rw [s.2.1.1, z, show σ.x.j = σ.rel.F.q.lo from s.1.2 a]; exact h _ (mem_map_of_mem m) e ((k.ok.run (F.ok 0).on).2 _ (head_mem k.one)).1
/-- the tk of a row is the token key in the leaf that Enrol makes -/
theorem tk_leaf (KG alg s) : E.tk o s = (leafK o KG E.ask alg s).2 := rfl
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.dev_rows
#print axioms LedgerRules.ChainCircuits.DevicePress.row_of
#print axioms LedgerRules.ChainCircuits.DevicePress.hu_of
#print axioms LedgerRules.ChainCircuits.DevicePress.hu_end
#print axioms LedgerRules.ChainCircuits.DevicePress.rows_end
#print axioms LedgerRules.ChainCircuits.DevicePress.pressed
