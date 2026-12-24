import LargeFew.Witness.Wire.Theft
import LargeFew.Witness.Wire.Cut

/-! # Rounds of signers on messages, with no corrupt party -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh LargeFew.Wire.Ends LargeFew.Plays
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} {α β : Type} {H : Bytes → Out} {G : Outer R} {C' : Finset p.Helper} {Q : ℕ} {key : Key} {W : Desk R}

theorem fx_look (z : Table R) : fx H G (α := no_index z.Val) (look z) = .pure (G z) := rfl
theorem fx_ite (c : Prop) [Decidable c] (a b : Hashed R α) : fx H G (if c then a else b) = if c then fx H G a else fx H G b := by split_ifs <;> rfl
theorem fx_each (n : ℕ) (f : Fin n → Hashed R α) : fx H G (each n f) = each n fun i => fx H G (f i) := by simp only [fx, hashed, via_each, LowBits.fixed_each]
/-- The memory of a signer, with the seeds that it has shown. -/
def mine (B : Book p) (j : p.Signer) : Own p × (Listing p → Word) := (own B j, fun l => B.shown l j)
def common (W : Desk R) := (W.book.key, W.book.handed, W.vault, W.book.batches, W.book.stock, W.book.begun, W.book.committed, W.named)
theorem reach_signers (S : Finset p.Signer) (d : α) {f : p.Signer → Player R α} (val : p.Signer → α) {Pre Post : p.Signer → Own p × (Listing p → Word) → Prop}
    (step : ∀ j ∈ S, ∀ W', common W' = common W → Pre j (mine W'.book j) → Reach H G ∅ C' ∅ Q key
      (fun r W'' => r = val j ∧ common W'' = common W' ∧ Post j (mine W''.book j) ∧ ∀ i ≠ j, mine W''.book i = mine W'.book i) (f j) W')
    (h : ∀ j ∈ S, Pre j (mine W.book j)) : Reach H G ∅ C' ∅ Q key
      (fun v W' => (v = fun j => if j ∈ S then val j else d) ∧ common W' = common W ∧ ∀ j ∈ S, Post j (mine W'.book j)) (all S d f) W := by
  refine (reach_each (fun j => if j ∈ S then val j else d) (fun k W' => common W' = common W ∧ ∀ j ∈ S, if j.val < k then Post j (mine W'.book j) else Pre j (mine W'.book j))
    (fun j W' ⟨a, b⟩ => ?_) ⟨rfl, by simpa using h⟩).mono fun v W' ⟨a, b, c⟩ => ⟨a, b, fun j hj => by simpa using c j hj⟩
  have next {i} (hi : i ∈ S) (ne : i ≠ j) : if i.val < j.val + 1 then Post i (mine W'.book i) else Pre i (mine W'.book i) := by
    have := b i hi; have ne : i.val ≠ j.val := fun e => ne (Fin.ext e)
    split_ifs at this ⊢ with u u' u'
    exacts [this, by omega, by omega, this]
  split_ifs with c
  · refine (step j c W' a (by simpa using b j c)).mono fun r W'' ⟨e₁, e₂, e₃, e₄⟩ => ⟨e₁, e₂.trans a, fun i hi => ?_⟩
    by_cases q : i = j
    · subst q; rw [if_pos (Nat.lt_succ_self _)]; exact e₃
    · rw [e₄ i q]; exact next hi q
  · exact reach_pure ⟨rfl, a, fun i hi => next hi fun q => c (q ▸ hi)⟩
theorem reach_reads (S : Finset p.Signer) (d : α) (z : p.Signer → Hash R) (f : (j : p.Signer) → (z j).Val → α) :
    Reach H G ∅ C' ∅ Q key (fun v W' => (v = fun j => if j ∈ S then f j (G (.hash (z j))) else d) ∧ W' = W) (all S d fun j => f j <$> play (.hash (z j))) W :=
  reach_each _ (fun _ W' => W' = W) (fun j W' e => by
    split_ifs; exacts [reach_map (reach_gives (x := .hash (z j)) (r := (G (.hash (z j)), W')) rfl ⟨rfl, e⟩), reach_pure ⟨rfl, e⟩]) rfl

variable (G) in
/-- The message of j on the view v. -/
def msgOf (v : View p) (j : p.Signer) : Message R :=
  (only v (termOf G ∅ (G (.streams v.list.coin.1)) v j + ∑ l ∈ (v.list.signers \ ∅).erase j, signed j l (G (.pads v) s(j, l))), 0) + bd G v j
def round (n : Coin p) (y : p.Said) (count : ℕ) : Player R (p.Signer → Message R) := all n.1.signers 0 fun j => (·.getD 0) <$> play (.step j n y count)
theorem reach_round {n : Coin p} {v : View p} {e y count} (picks : List Pick) (hk : W.book.key = some key.pub) (seeds : v.seeds = some e) (coin : v.list.coin = n)
    (formed : Formed R v y) (fit : v.told.length + (numbers R v y).length = v.picks.length ∧ count ≤ 16 ∧ v.picks.length + count ≤ v.list.positions.length ∧
      (v.answered < v.picks.length ∨ 0 < count))
    (pick : Gives H key ((List.range' v.picks.length count).mapM (pick key.pub v.list e)) W.vault (picks.map some)) (h : ∀ j ∈ n.1.signers, (mine W.book j).1.lists n = some v) :
    let v' : View p := { v with steps := v.steps ++ [⟨numbers R v y, picks, y⟩] }
    Reach H G ∅ C' ∅ Q key (fun m W' => (m = fun j => if j ∈ n.1.signers then msgOf G v' j else 0) ∧ common W' = common W ∧
      ∀ j ∈ n.1.signers, (mine W'.book j).1.lists n = some v') (round n y count) W := by
  intro v'
  refine reach_signers (Pre := fun _ m => m.1.lists n = some v) (Post := fun _ m => m.1.lists n = some v') _ _ _ (fun j _ W' a b => ?_) h
  simp only [common, Prod.mk.injEq] at a
  have b : W'.book.lists j n = some v := b
  let B := (W'.book.setMarks j fun z => if ∃ i < count, z = .kit (v.list.at (v.picks.length + i)).kit then .masked n else W'.book.mark j z).send j v'
  have held : B.lists j n = some v' := by simp [B, Book.send, Book.put, v', coin]
  refine reach_map (reach_gives (r := (some (msgOf G v' j), { W' with book := B })) ?_ ⟨rfl, rfl, held, fun i hi => by simp [mine, own, B, Book.send, Book.put, Book.setMarks, hi]⟩)
  simp only [move, b, Option.elim_some]
  rw [fx_bind, fx_booked _ id, step_some (a.1.trans hk)]
  simp only [Book.act, b, Option.elim_some, seeds]
  rw [if_pos ⟨formed, fit⟩, lawWith_seq, a.2.2.1, pick]
  simp only [pure, PMF.pure_bind, List.mem_map, reduceCtorEq, and_false, exists_false, if_false, List.filterMap_map, id_comp, List.filterMap_some]
  erw [lawWith_pure]
  rw [PMF.pure_map, PMF.pure_bind]
  rw [← seeds]
  erw [held]
  simp only [decide_true, Option.filter, if_true]
  rw [Option.elim_some, fx_map, ← lift_send, fx_lift, ev_send, PMF.pure_map]; rfl

variable {x : p.Req} {j : p.Signer}
theorem reach_draw (i : Fin p.most) (hk : W.book.key = some key.pub) (h : ∀ j ∈ x.signers, (mine W.book j).1.salts = 0) (i0 : i.val = 0) :
    Reach H G ∅ C' ∅ Q key (fun c W' => (c = fun j => if j ∈ x.signers then G (.hash (.commit j 1 0 (G (.seed j 1 0)))) else 0) ∧ common W' = common W ∧
      ∀ j ∈ x.signers, (mine W'.book j).1.newest = some (1, 1)) (all x.signers (0 : Digest) fun j => (fun r => (r.map (·.2 i)).getD 0) <$> play (.draw j 1)) W := by
  refine reach_signers (Pre := fun _ m => m.1.salts = 0) (Post := fun _ m => m.1.newest = some (1, 1)) _ _ _ (fun j _ W' a b => ?_) h
  simp only [common, Prod.mk.injEq] at a
  have b : W'.book.salts j = 0 := b
  refine reach_map (reach_gives (r := (some (1, fun t => if t.val < 1 then G (.hash (.commit j 1 t (G (.seed j 1 t)))) else 0), { W' with book := W'.book.drawn j 1 })) ?_
    ⟨by show (if i.val < 1 then _ else _) = _; rw [i0, if_pos one_pos], rfl, by simp [mine, own, Book.drawn, b], fun i hi => by simp [mine, own, Book.drawn, hi]⟩)
  simp only [move]
  rw [fx_bind, fx_pured (r := (some 1, W'.book.drawn j 1)) (by
    rw [step_some (a.1.trans hk)]; simp only [Book.act]; rw [if_pos ⟨notMem_empty _, by have := i.2; omega⟩, b]; simp only [Book.drawn, b])]
  simp only [PMF.pure_bind, Option.elim_some, fx_map, fx_each, fx_ite, fx_bind, fx_look, fx_pure, ← apply_ite PMF.pure, each_pure', PMF.pure_map]
theorem reach_take (sz : Sized x) (salts : ∀ j ∈ x.signers, x.salt j = 1) (w : Moulin.Digits) (J : Job R) {a κ} (ha : a ∈ x.allAttempts) (hκ : κ ∈ x.allKits)
    (hk : W.book.key = some key.pub) (done : ∀ a ∈ x.helpers \ ∅, (a, x) ∈ W.book.handed) (h : ∀ j ∈ x.signers, (mine W.book j).1.newest = some (1, 1)) :
    Reach H G ∅ C' ∅ Q key (fun _ W' => common W' = common W ∧ ∀ j ∈ x.signers, let m := (mine W'.book j).1
        (x, 0) ∈ m.coins ∧ m.mark (.attempt a) = .free ∧ m.mark (.kit κ) = .free ∧ m.took a = w)
      (all x.signers False fun j => play (.take j x (fun _ => w) (∑ h, (if h ∈ x.helpers \ ∅ then handOf G ∅ C' ∅ J x h else ⟨0, 0, 0⟩).macs j))) W := by
  refine (reach_signers (Pre := fun _ m => m.1.newest = some (1, 1)) (Post := fun _ m => (x, 0) ∈ m.1.coins ∧ m.1.mark (.attempt a) = .free ∧ m.1.mark (.kit κ) = .free ∧
    m.1.took a = w) _ _ (fun _ => True) (fun j hj W' e b => ?_) h).mono fun _ _ h => h.2
  simp only [common, Prod.mk.injEq] at e
  have b : W'.book.newest j = some (1, 1) := b
  have t : W'.book.Takes j x := ⟨hj, sz, ⟨_, b, (salts j hj).symm⟩, fun i _ hi => e.2.1 ▸ done i (by simpa using hi)⟩
  refine reach_gives (x := .take j x _ _) (r := (True, { W' with book := W'.book.taken j x fun _ => w })) ?_ ⟨rfl, rfl, by simp [mine, own, Book.taken, Book.setMarks, Request.Has, b, ha, hκ],
    fun i hi => by simp [mine, own, Book.taken, Book.forgot, Book.setMarks, hi]⟩
  simp only [move, if_pos t, macsHold, fx_bind, fx_map, fx_each, fx_ite, fx_look, fx_pure, ← apply_ite PMF.pure, each_pure', PMF.pure_map, PMF.pure_bind]
  refine fx_pured (x := .take j x _) (r := (True, W'.book.taken j x fun _ => w)) ?_ _
  rw [step_some (e.1.trans hk)]; simp only [Book.act]
  rw [if_pos t, if_pos (sum_congr rfl fun h _ => by by_cases c : h ∈ x.helpers <;> simp [handOf, hj, c])]; rfl
theorem mine_completed (B : Book p) (j l e named) : mine (B.completed ∅ j l e named) = mine (B.listed j l e) := rfl
theorem mine_voided (B : Book p) (j l e) : mine (B.voided j l e) = mine (B.listed j l e) := rfl
theorem fx_seed {j n msg root pairs} {f : Word → Book p} (h : W.book.step ∅ ∅ Q True (.list j n msg root pairs 0) = (fun e : Word => (some e, f e)) <$> vault .seed ∨
    ∃ a b c, W.book.step ∅ ∅ Q True (.list j n msg root pairs 0) = (fun e : Word => (some e, f e)) <$> vault (.complete a b c)) :
    fx H G (move ∅ C' ∅ Q key (.list j n msg root pairs) W) = .pure (some (G (.seed j (n.1.salt j) n.2)), { W with book := f (G (.seed j (n.1.salt j) n.2)) }) := by
  rw [move, booked_eq (g := H)]
  obtain h | ⟨_, _, _, h⟩ := h <;> rw [h] <;> rfl
theorem reach_list {l : Listing p} {a κ w} (coin : l.coin = (x, 0)) (pos : l.positions = [⟨a, w, κ⟩]) (pair : x.Pairs a κ) (hk : W.book.key = some key.pub)
    (h : ∀ j ∈ x.signers, let m := (mine W.book j).1; (x, 0) ∈ m.coins ∧ m.mark (.attempt a) = .free ∧ m.mark (.kit κ) = .free ∧ m.took a = w) :
    Reach H G ∅ C' ∅ Q key (fun e W' => (e = fun j => if j ∈ x.signers then G (.seed j (x.salt j) 0) else 0) ∧ common W' = common W ∧
      ∀ j ∈ x.signers, (mine W'.book j).1.lists (x, 0) = some { list := l } ∧ (mine W'.book j).2 l = G (.seed j (x.salt j) 0))
      (all x.signers (0 : Word) fun j => (·.getD 0) <$> play (.list j (x, 0) l.msg l.root [(a, κ)])) W := by
  refine reach_signers (Pre := fun _ m => (x, 0) ∈ m.1.coins ∧ m.1.mark (.attempt a) = .free ∧ m.1.mark (.kit κ) = .free ∧ m.1.took a = w)
    (Post := fun j m => m.1.lists (x, 0) = some { list := l } ∧ m.2 l = G (.seed j (x.salt j) 0)) _ _ _ (fun j hj W' e b => ?_) h
  simp only [common, Prod.mk.injEq, mine, own] at e b
  have same : W'.book.listing j (x, 0) l.msg l.root [(a, κ)] = l := by obtain ⟨_, _, _, _⟩ := l; simp_all [Book.listing]
  have t : W'.book.Lists j l := ⟨coin ▸ b.1, by simp [pos], by rw [pos, Profile.longest]; split_ifs <;> simp, by simp [Listing.items, pos],
    by simp [Listing.items, pos, b], by simpa [pos, coin] using pair⟩
  have fin (B : Book p) (k : mine B = mine (W'.book.listed j l (G (.seed j (x.salt j) 0)))) (k' : (B.key, B.handed, B.batches, B.stock, B.begun, B.committed) =
      (W'.book.key, W'.book.handed, W'.book.batches, W'.book.stock, W'.book.begun, W'.book.committed)) :
      common { W' with book := B } = common W' ∧ ((mine B j).1.lists (x, 0) = some { list := l } ∧ (mine B j).2 l = G (.seed j (x.salt j) 0)) ∧
      ∀ i ≠ j, mine B i = mine W'.book i := by
    refine ⟨by simp only [Prod.mk.injEq] at k'; simp only [common, k'], by rw [k]; simp [mine, own, Book.listed, Book.marked, Book.send, Book.put, coin], fun i hi => ?_⟩
    rw [k]; simp only [mine, own, Book.listed, Book.marked, Book.send, Book.put, Book.setMarks, update_of_ne hi, Prod.mk.injEq, true_and]
    funext l'; by_cases q : l' = l
    · subst q; rw [update_self, update_of_ne hi]
    · rw [update_of_ne q]
  have run := (step_some (C := ∅) (Cs := ∅) (Q := Q) (e.1.trans hk) True _).trans (Book.act_list True _ j (x, 0) l.msg l.root [(a, κ)] 0)
  simp only [same, if_pos t] at run
  split_ifs at run
  · exact reach_map (reach_gives (fx_seed (.inr ⟨_, _, _, run⟩)) ⟨rfl, fin _ (mine_completed ..) (by dsimp only [Book.completed, Book.note, Book.listed, Book.marked, Book.send, Book.put, Book.setMarks])⟩)
  · exact reach_map (reach_gives (fx_seed (.inr ⟨_, _, _, run⟩)) ⟨rfl, fin _ (mine_voided ..) (by dsimp only [Book.voided, Book.listed, Book.marked, Book.send, Book.put, Book.setMarks])⟩)
  · exact reach_map (reach_gives (fx_seed (.inl run)) ⟨rfl, fin _ rfl (by dsimp only [Book.listed, Book.marked, Book.send, Book.put, Book.setMarks])⟩)
theorem reach_seeds {l : Listing p} (coin : l.coin = (x, 0)) (salts : ∀ j ∈ x.signers, x.salt j = 1) {e : Seeds p} (he : e = fun j => if j ∈ x.signers then G (.seed j (x.salt j) 0) else 0)
    (root : l.root = fun j => if j ∈ x.signers then G (.hash (.commit j 1 0 (G (.seed j 1 0)))) else 0) (hk : W.book.key = some key.pub)
    (h : ∀ j ∈ x.signers, (mine W.book j).1.lists (x, 0) = some { list := l } ∧ (mine W.book j).2 l = G (.seed j (x.salt j) 0)) :
    Reach H G ∅ C' ∅ Q key (fun _ W' => common W' = common W ∧ ∀ j ∈ x.signers, (mine W'.book j).1.lists (x, 0) = some ⟨l, some e, []⟩)
      (all x.signers False fun j => play (.seeds j (x, 0) e)) W := by
  refine (reach_signers (Pre := fun j m => m.1.lists (x, 0) = some { list := l } ∧ m.2 l = G (.seed j (x.salt j) 0)) (Post := fun _ m => m.1.lists (x, 0) = some ⟨l, some e, []⟩)
    _ _ (fun _ => True) (fun j hj W' a b => ?_) h).mono fun _ _ h => h.2
  simp only [common, Prod.mk.injEq, mine, own] at a b
  refine reach_gives (x := .seeds j (x, 0) e) (r := (True, { W' with book := W'.book.put j ⟨l, some e, []⟩ })) ?_ ⟨rfl, rfl, by simp [mine, own, Book.put, coin], fun i hi => by simp [mine, own, Book.put, hi]⟩
  simp only [move, b.1, Option.elim_some, if_true, Wire.opening, fx_bind, fx_map, fx_each, fx_ite, fx_look, fx_pure, ← apply_ite PMF.pure, each_pure', PMF.pure_map, PMF.pure_bind]
  refine fx_pured (x := .seeds j (x, 0) e) (r := (True, W'.book.put j ⟨l, some e, []⟩)) ?_ _
  rw [step_some (a.1.trans hk)]; simp only [Book.act, Book.onList, b.1, Option.elim_some]
  rw [if_pos]; · rfl
  refine ⟨trivial, by rw [he, b.2]; exact if_pos hj, fun i => ?_⟩
  by_cases c : i ∈ x.signers
  · have : e i = G (.seed i 1 0) := by rw [he, ← salts i c]; exact if_pos c
    simp only [Listing.signers, coin, root, c, if_true]
    rw [coin, this, salts i c]
  · simp [Listing.signers, coin, he, c]
theorem reach_respond {n : Coin p} {v : View p} (pos : 0 < v.answered) (home : home v 0 = v) (hk : W.book.key = some key.pub) (h : ∀ j ∈ n.1.signers, (mine W.book j).1.lists n = some v) :
    Reach H G ∅ C' ∅ Q key (fun z W' => (z = fun j => if j ∈ n.1.signers then response (weigh v.list.coin.1 ∅ (G (.streams v.list.coin.1) · j)) v 0 + lockOf G v 0 j else 0) ∧
      common W' = common W) (all n.1.signers (0 : Vec 5 Fq) fun j => (·.getD 0) <$> play (.respond j n 0)) W := by
  refine (reach_signers (Pre := fun _ m => m.1.lists n = some v) (Post := fun _ _ => True) _ _ _ (fun j _ W' a b => ?_) h).mono fun _ _ h => ⟨h.1, h.2.1⟩
  simp only [common, Prod.mk.injEq] at a
  have b : W'.book.lists j n = some v := b
  refine reach_map (reach_gives (r := (some _, W')) ?_ ⟨rfl, rfl, trivial, fun _ _ => rfl⟩)
  simp only [move]
  rw [fx_bind, fx_pured (r := (True, W'.book)) (by rw [step_some (a.1.trans hk)]; simp only [Book.act, Book.onList, b, Option.elim_some, if_pos pos])]
  simp only [PMF.pure_bind, decide_true, b, Option.filter, if_true, Option.elim_some, home]
  rw [fx_map, ← lift_respond, fx_lift, ev_respond, PMF.pure_map]

end LargeFew.Witness
