import MoulinCores.Proof.Engine.SimCollectNames
import MoulinCores.Proof.Engine.SimCollectWire
import MoulinCores.Proof.Engine.Values

/-! # A signer takes a pass: the desk and the vault -/
noncomputable section
namespace MoulinCores.Run.Over.Collect
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
variable {s : F.Home C C'} {f : (F.setting C C').Func} {name : ℕ → Option F.Dg} {T : Tab (ZV F C C')} {s₁ : Vec 5 ℤ}
variable {j : p.Party} {m n : ℕ} {o : F.Order} {rid : F.Dg} {B : (F.setting C C').Record} {r : MoulinCores.Request p}
variable {out : (F.setting C C').Result} {y : (F.setting C C').Outs} {W : Desk F.rings} {V : Vault p} {yy : Name → p.Party → Vec 5 Fq}
variable {J : F.Index → Vec 6 ℕ} {υ : F.Index → High}

/-- The number of attempts in the batch. -/
def count (o : F.Order) : ℕ := if o.program = .attempts then o.size else 0
theorem lt_count {a : ℕ} : a < count o ↔ o.program = .attempts ∧ a < o.size := by unfold count; split_ifs with h <;> simp [h]
variable (s W n o r j y J) in
/-- The desk after the move. -/
abbrev desk : Desk F.rings := passed (deskAt W n (count o) J F.most) n r j (o.split y) (holds o s.named y)
theorem size_le (hs : Sound X s₁ f T) (a : At s f name n o rid B) : o.size ≤ F.most := by
  obtain ⟨o', e, l, -⟩ := hs.request rid B a.2.2.1
  obtain rfl : o = o' := Sum.inl.inj (a.2.2.2.symm.trans e)
  exact l
theorem new_rounded (hs : Sound X s₁ f T) (h : Names N s f name) (t : Takes s f name j m n o rid B r out y) (a : Name) :
    (a.1 = n ∧ a.2 < F.most ∧ a.2 < count o) ↔ a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size := by
  obtain ⟨e₁, -, e₂, -⟩ := h.request n o r t.at'.1 t.request
  have := size_le hs t.at'
  rw [lt_count, e₁, e₂]
  exact ⟨fun c => ⟨c.1, c.2.2⟩, fun c => ⟨c.1, by omega, c.2⟩⟩
theorem holds_key (k : F.rings.Holds) (a : ℕ) : (holds o k y a).s₁ = k.s₁ ∧ (holds o k y a).s₂ = k.s₂ ∧ (holds o k y a).gamma = k.gamma := by
  unfold holds; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem key_some (h : Names N s f name) (a : At s f name n o rid B) : s.desk.book.key ≠ none := fun e => by
  have := a.1
  rw [h.key.2.2 e] at this; cases this
/-- A batch that a signer has passed has its record and its first pass. -/
theorem first_of_passed (h : Names N s f name) {l k} (e : s.desk.book.status l k = .passed) :
    ∃ o rid B g y, At s f name k o rid B ∧ B.first = some (g, y) := by
  obtain ⟨out, z⟩ := Option.isSome_iff_exists.1 ((h.results l k).1.2 e)
  obtain ⟨o, rid, B, y, a, b, -⟩ := h.batch _ _ ((h.results l k).2 out z).1
  exact ⟨o, rid, B, _, y, a, b⟩

theorem desks (hs : Sound X s₁ f T) (h : Names N s f name) (d : Desks s f name W) (t : Takes s f name j m n o rid B r out y)
    (hJ : ∀ a, o.Has .attempts a → J a = Order.sumOfCells a B.named) : Desks (home s j n r out) f name (desk s j n o r y W J) := by
  have here : (home s j n r out).desk.book.status j n = .passed := by rw [status_home, if_pos ⟨rfl, rfl⟩]
  have named (k) : (desk s j n o r y W J).named k =
    if k = none ∨ k = some n then some ((W.named k).getD (holds o s.named y)) else W.named k := rfl
  have splits (k) : (desk s j n o r y W J).book.splits k = update W.book.splits n (some ((W.book.splits n).getD (o.split y))) k := rfl
  refine { d with book := ?_, key := fun k e => ?_, passed := fun k => ⟨fun e => ?_, fun o' rid' B' g y' l a b e => ?_⟩,
                  lead := fun k o' rid' B' a at' e i => ?_ }
  · have e : {a : Name | a.1 = n ∧ a.2 < F.most ∧ a.2 < count o} = {a | a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size} :=
      Set.ext (new_rounded hs h t)
    obtain ⟨Bw, b, c, d', e'⟩ := W
    have hb : Bw = graft s.desk.book Bw := d.book
    simp only [desk, passed, deskAt, e]
    rw [hb]; rfl
  · rw [named, if_pos (.inl rfl)] at e
    obtain rfl := Option.some.inj e
    rcases z : W.named none with _ | k
    · exact ⟨(h.key.2.1 (key_some h t.at')).1, holds_key _ _⟩
    · exact d.key k z
  · have kn : k ≠ n := by rintro rfl; exact e j here
    rw [named, if_neg (by simp [kn]), splits, update_of_ne kn]
    exact (d.passed k).1 fun l z => e l (passed_home z)
  · refine ⟨by rw [named, if_pos (.inl rfl)]; rfl, ?_⟩
    by_cases kn : k = n
    · subst kn
      obtain ⟨rfl, rfl, rfl⟩ := at_unique t.at' a
      obtain ⟨-, rfl⟩ : out.digest = g ∧ y = y' := by simpa using t.first.symm.trans b
      rw [named, if_pos (.inr rfl), splits, update_self]
      by_cases z : ∃ l, s.desk.book.status l k = .passed
      · obtain ⟨l, z⟩ := z
        obtain ⟨-, u, v⟩ := (d.passed k).2 o rid B _ y l t.at' t.first z
        rw [u, v]; exact ⟨rfl, rfl⟩
      · obtain ⟨u, v⟩ := (d.passed k).1 fun l c => z ⟨l, c⟩
        rw [u, v]; exact ⟨rfl, rfl⟩
    · rw [status_home, if_neg fun c => kn c.2] at e
      rw [named, if_neg (by simp [kn]), splits, update_of_ne kn]
      exact ((d.passed k).2 o' rid' B' g y' l a b e).2
  · show (if Fresh W n (count o) F.most (k, a.val) then fun l => ((wide J a l / 2 ^ (p.r - 4) : ℕ) : ZMod 16) else W.lead (k, a)) i = _
    split_ifs with z
    · obtain rfl : k = n := z.1.1
      obtain ⟨rfl, rfl, rfl⟩ := at_unique t.at' at'
      rw [wide_val, hJ a (lt_count.1 z.1.2.2)]
    · exact d.lead k o' rid' B' a at' (e.elim id fun c => by_contra fun c' => z ⟨c, c'⟩) i

/-- Some signer is honest. -/
theorem exists_honest (G : Given X) (c : p.Crew) : ∃ l ∈ p.signers c, l ∉ C := by
  by_contra z
  have a : p.signers c ⊆ C'.1 := fun l hl => G.setting.within (by_contra fun u => z ⟨l, hl, u⟩)
  have b := card_le_card a
  have := G.profile.sizes
  rw [C'.2, this.2.2 c] at b
  omega
theorem prog_eq (hs : Sound X s₁ f T) (a : At s f name n o rid B) : B.req = o.request (X.layout o) := by
  obtain ⟨o', e, -, l, -⟩ := hs.request rid B a.2.2.1
  obtain rfl : o = o' := Sum.inl.inj (a.2.2.2.symm.trans e)
  exact l
/-- In a batch that all have joined, each honest signer has joined in the book. -/
theorem busy (G : Given X) (hs : Sound X s₁ f T) (h : Names N s f name) (a : At s f name n o rid B) (b : B.Joined) {l}
    (hl : l ∈ p.signers o.crew) (hc : l ∉ C) : s.desk.book.status l n ≠ .idle :=
  (h.status.1 n o rid B a l).2 ⟨hl, b l (by rw [prog_eq hs a]; exact (G.frame.roles o.crew).1 hl) hc⟩

omit [Draws] in
theorem tie_amend (v : F.e.Dealt) (ω : F.e.Words) (g d) : tie (amend v ω g d) = tie (ω g d) := by
  unfold amend; split_ifs with h
  exacts [h.2, rfl]
omit [Draws] in
theorem residues_amend (v : F.e.Dealt) (ω : F.e.Words) : F.e.residues (amend v ω) = F.e.residues ω := by
  funext i; simp only [Engine.residues, Engine.residue, tie_amend]
/-- The named bits are those that stand for the dealers in `C⁺` of a group. -/
def Agrees (v w : F.e.Dealt) (g : Fin F.e.groups) : Prop := v.bad g = w.bad g ∧ ∀ d ∈ w.bad g, v.bits g d = w.bits g d
theorem amend_first (ok : F.Ok) {v : F.e.Dealt} {ω : F.e.Words} {t : F.Streams} {a g} {named : F.Values}
    (h : Agrees v (o.dealt (C' := C') t a (some named)) g) (e : ω g = firstWords C' o t a g) : amend v ω g = wordsOf C' o t named a g :=
  Values.amend_words ok t a g e h.1 fun d hd => h.2 d (h.1 ▸ hd)
variable (s f name r n) in
/-- The value named at the rounding of attempt `a` holds the bits from the batch that made each block. -/
def Stands (v : F.e.Dealt) (a : ℕ) : Prop := ∀ g n' o' rid' B' (a' : F.Index), (r.blockAt n a (F.home g)).1 = (n', (a' : ℕ)) →
  At s f name n' o' rid' B' → Born B' o' → Agrees v (o'.dealt (C' := C') (f.streams B'.req.prog rid') a' (some B'.named)) g

/-- The words of the blocks of an attempt. -/
theorem words (G : Given X) (hs : Sound X key.2.1 f T) (h : Names N s f name) (z : Secrets key s f name W V yy) (at' : At s f name n o rid B)
    (born : Born B o) (q : s.desk.book.requests[n]? = some r) {a : F.Index} (ha : o.Has .attempts a) {v} (hv : Stands s f name n r v a) :
    ∃ ω : p.Slot → F.e.Words,
    (∀ g, o.New a (F.home g) → amend v (ω (F.home g)) g = wordsOf C' o (f.streams B.req.prog rid) B.named a g) ∧
    (∀ i, ¬ o.New a (p.slot i) → B.car .residue (a, i) = F.e.residues (amend v (ω (p.slot i))) i ∧
      ∀ k, B.car .bit (a, i, k) = F.bits.up (keptOf (amend v (ω (p.slot i))) i k)) ∧
    ∀ i, BlockIs (V.cores (r.blockAt n a (p.slot i))) (ω (p.slot i)) := by
  have each (b : p.Slot) : ∃ ω : F.e.Words, (o.New a b → ∀ g, F.home g = b → amend v ω g = wordsOf C' o (f.streams B.req.prog rid) B.named a g) ∧
      ∀ i, p.slot i = b → (¬ o.New a b → B.car .residue (a, i) = F.e.residues (amend v ω) i ∧
        ∀ k, B.car .bit (a, i, k) = F.bits.up (keptOf (amend v ω) i k)) ∧ BlockIs (V.cores (r.blockAt n a b)) ω := by
    obtain ⟨-, u⟩ := (h.request n o r at'.1 q).2.2.2 a ha
    rcases e : o.carried a b with _ | x
    · obtain ⟨ω, w₁, w₂⟩ := z.cores n o rid B a b at' born ⟨ha, e⟩
      have blk : r.blockAt n a b = ((n, (a : ℕ)), b) := by rw [MoulinCores.Request.blockAt, (u b).1 e]; rfl
      refine ⟨ω, fun _ g hg => amend_first G.frame (hv g n o rid B a (by rw [hg, blk]) at' born) (w₂ g hg), fun i _ => ⟨fun c => (c ⟨ha, e⟩).elim, ?_⟩⟩
      rwa [blk]
    · by_cases hb : ∃ i, p.slot i = b
      · obtain ⟨n', o', rid', B', y', ω₁, w₁, w₂, nw, w₃, w₄⟩ := z.carried rid B o a b x at'.2.2.1 at'.2.2.2 ha e hb
        obtain ⟨k, v₁, v₂⟩ := (u b).2 x e
        obtain ⟨o'', rid'', B'', y'', v₃, v₄, -⟩ := h.batch _ _ v₁
        obtain rfl := at_digest hs h.orders.1 w₁ v₃ w₂ v₄
        have bo := (hs.first rid' B' o' _ y' w₁.2.2.1 w₁.2.2.2 w₂).1.born
        obtain ⟨ω, c₁, c₂⟩ := z.cores n' o' rid' B' x.2.2 b w₁ bo nw
        have blk : r.blockAt n a b = ((n', (x.2.2 : ℕ)), b) := by rw [MoulinCores.Request.blockAt, v₂]; rfl
        refine ⟨ω, fun c => by simp [Order.New, e] at c, fun i hi => ⟨fun _ => ?_, by rwa [blk]⟩⟩
        have hg : F.home (F.e.seat i).1 = b := (G.frame.engine.2.2 i).symm.trans hi
        have same : amend v ω (F.e.seat i).1 = ω₁ (F.e.seat i).1 :=
          (amend_first G.frame (hv _ n' o' rid' B' x.2.2 (by rw [hg, blk]) w₁ bo) (c₂ _ hg)).trans (w₃ _ hg).symm
        simpa only [Engine.residues, keptOf, same] using w₄ i hi
      · exact ⟨0, fun c => by simp [Order.New, e] at c, fun i hi => (hb ⟨i, hi⟩).elim⟩
  choose ω h₁ h₂ using each
  exact ⟨ω, fun g c => h₁ _ c g rfl, fun i => (h₂ _ i rfl).1, fun i => (h₂ _ i rfl).2⟩

theorem secrets (vo : ValuesOut) (G : Given X) (hs : Sound X key.2.1 f T) (h : Names N s f name) (d : Desks s f name W)
    (z : Secrets key s f name W V yy) (t : Takes s f name j m n o rid B r out y)
    (hJ : ∀ a, o.Has .attempts a → J a = Order.sumOfCells a B.named)
    (hυ : ∀ a i, o.Has .attempts a → υ a i = o.others (C' := C') (f.streams B.req.prog rid) (fun _ => True) a i)
    {v : ℕ → F.e.Dealt} (hv : ∀ a, Stands s f name n r (v a) a) :
    Secrets key (home s j n r out) f name (desk s j n o r y W J) (vaultAt W V n (count o) J υ (fun a => F.named (v a)) F.most) yy := by
  have done := (hs.first rid B o _ y t.at'.2.2.1 t.at'.2.2.2 t.first).1
  refine { z with tries := fun k o' rid' B' r' a at' born ha q => ?_, rounded := fun k o' rid' B' a x i at' e => ?_ }
  · have old := z.tries k o' rid' B' r' a at' born ha q
    have same : (desk s j n o r y W J).book.splits (r'.nonce a).1 = W.book.splits (r'.nonce a).1 := by
      show update W.book.splits n (some ((W.book.splits n).getD (o.split y))) _ = _
      rw [update_apply]; split_ifs with e
      · obtain ⟨l, l₁, l₂⟩ := exists_honest G o'.crew
        obtain ⟨e₁, -, e₂, -⟩ := h.request k o' r' at'.1 q
        have c := (h.carried l k r' (.nonce (r'.nonce a)) q (busy G hs h at' born.1 l₁ l₂)
          ⟨e₁.trans ha.1, a, e₂ ▸ ha.2, .inl rfl⟩).1
        obtain ⟨o₂, rid₂, B₂, g₂, y₂, u, v⟩ := first_of_passed h c
        have w := ((d.passed _).2 o₂ rid₂ B₂ g₂ y₂ l u v c).2.2
        have w' : W.book.splits (r'.nonce a).1 = some (o₂.split y₂) := w
        rw [← e, w']; rfl
      · rfl
    rw [same]
    by_cases c : Fresh W n (count o) F.most (k, a.val)
    · rw [show (vaultAt W V n (count o) J υ (fun a => F.named (v a)) F.most).tries (k, a) = roundTry V (k, a) (wide J a) (wide υ a) (F.named (v a)) from if_pos c]; exact old
    · rw [show (vaultAt W V n (count o) J υ (fun a => F.named (v a)) F.most).tries (k, a) = V.tries (k, a) from if_neg c]; exact old
  · show (let value (k : Sort') (m : F.Made k) : Option (F.kind k).P := (B'.outputs (f.streams B'.req.prog rid') x rid' k m).map (·.2)
      value .residue (true, a, i) = some ((if Fresh W n (count o) F.most (k, a.val) then roundTry V (k, a) (wide J a) (wide υ a) (F.named (v a))
        else V.tries (k, a)).point i) ∧ ∀ b, value .bit (.inr (.inl (a, i, b))) = some (F.bits.up (F.rings.digitsOf
          (if Fresh W n (count o) F.most (k, a.val) then fun l => ((wide J a l / 2 ^ (p.r - 4) : ℕ) : ZMod 16) else W.lead (k, a))
          (if Fresh W n (count o) F.most (k, a.val) then roundTry V (k, a) (wide J a) (wide υ a) (F.named (v a)) else V.tries (k, a)).arc (i, b))))
    split_ifs with c
    swap
    · exact z.rounded k o' rid' B' a x i at' (e.elim id fun u => by_contra fun u' => c ⟨u, u'⟩)
    obtain rfl : k = n := c.1.1
    obtain ⟨rfl, rfl, rfl⟩ := at_unique t.at' at'
    have ha : o.Has .attempts a := lt_count.1 c.1.2.2
    obtain ⟨ω, w₁, w₂, w₃⟩ := words G hs h z t.at' done.born t.request ha (hv a)
    obtain ⟨plan, dither, -⟩ := z.tries k o rid B r a t.at' done.born ha t.request
    have req := prog_eq hs t.at'
    obtain ⟨o₁, e₁, -, -, -, -, fair, -⟩ := hs.request rid B t.at'.2.2.1
    have fair := fair (f.streams B.req.prog rid)
    rw [req] at fair
    obtain ⟨v₁, v₂, -⟩ := (vo p F C C' X o key.2.1 (B.hand (f.streams B.req.prog rid)) (B.privs x) B.named B.stage G (size_le hs t.at') fair done.stage a).2.2
      ha done.ties (fun i => done.grid a i ha) (fun b => amend (v a) (ω b)) w₁ w₂ i
    have val (k : Sort') (m : F.Made k) : (B.outputs (f.streams B.req.prog rid) x rid k m).map (·.2) = (o.out k m).map fun u =>
        (o.program' (X.layout o)).wire u.wire none (B.hand (f.streams B.req.prog rid))
          ((o.program' (X.layout o)).run (B.hand (f.streams B.req.prog rid)) (B.privs x) B.named B.stage) := by
      simp only [Record.outputs, Record.run, req, Option.map_map]; rfl
    have block : (V.tries (k, a)).plan.block i = r.blockAt k a (p.slot i) := by rw [plan]; rfl
    rw [wide_val, wide_val, hJ a ha]
    refine ⟨(val _ _).trans (v₁.trans ?_), fun b => (val _ _).trans ((v₂ b).trans ?_)⟩
    · simp only [roundTry, block, (w₃ i).1, residues_amend]
    · simp only [roundTry, block, (w₃ i).1, (w₃ i).2, G.frame.lift, residues_amend, dither, hυ a i ha, Rings.digitsOf]; rfl

end MoulinCores.Run.Over.Collect
