import HelpedWhiteout.Witness.RunBase
/-! # One step of an honest party -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting} {α : Type} {g : (x : Point G) → x.Ans} {tr : Bytes} {s : Mem G} {k : Secrets G}
  {K : Secrets G → Prop} {Pb : Batch G → Prop} {Pr : Request G → Prop} {i : Party G} {sv : Book.Saved G.N Dig (Fin 128)}

abbrev Proc (G : Setting) := Book.Proc G.N Dig (Fin 128) (Bytes × Pad G.b)
/-- The batches that were dealt meet `Pb`, and the requests that were bound meet `Pr`. -/
def Fine (Pb : Batch G → Prop) (Pr : Request G → Prop) : Book.Event G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes → Prop
  | .dealt _ b _ _ => Pb b | .bound _ _ _ rq => Pr rq | _ => True
def Inv (K : Secrets G → Prop) (Pb : Batch G → Prop) (Pr : Request G → Prop) (s : Mem G) (k : Secrets G) : Prop :=
  K k ∧ ∀ e ∈ s.log, Fine Pb Pr e
theorem Inv.mono {K' Pb' Pr'} (h : Inv K Pb Pr s k) (a : K' k) (b : ∀ x, Pb x → Pb' x) (c : ∀ x, Pr x → Pr' x) : Inv K' Pb' Pr' s k :=
  ⟨a, fun e he => by have := h.2 e he; cases e <;> first | trivial | exact b _ this | exact c _ this⟩
/-- Party `i` runs a process that meets `P` and agrees with the disk on the state `sv`. -/
def At (i : Party G) (v : View G) (sv : Book.Saved G.N Dig (Fin 128)) (P : Proc G → Prop) : Prop :=
  ∃ a, v.proc = some a ∧ a.i = i ∧ a.last = sv ∧ v.disk = sv ∧ P a
/-- What a process keeps of the batch `b` with its one place. -/
def Has (b : Batch G) (ready : Bool) (tk : Option (Book.Token G.N Dig (Bytes × Pad G.b))) (rep : Fin 128 → ℕ) (a : Proc G) : Prop :=
  ∃ h, a.held b.rid = some h ∧ h.b = b ∧ h.ready = ready ∧ h.token 0 = tk ∧ h.report = rep
theorem after_of {Post : α → View G → Log G → Prop} {r s' k' a e} (inv : Inv K Pb Pr s k) (hp : s'.procs = update s.procs i (some a))
    (hd : ∀ j, j ≠ i → s'.disk j = s.disk j) (ht : ∀ j : Party G, j ≠ i → ∀ x, k'.token (j, x) = k.token (j, x)) (hl : s'.log = e ++ s.log)
    (hK : K k') (fine : ∀ x ∈ e, Fine Pb Pr x) (p : Post r ⟨some a, s'.disk i, fun x => k'.token (i, x)⟩ (e ++ s.log)) :
    After (Inv K Pb Pr) i Post s k r s' k' := by
  refine ⟨⟨hK, fun x hx => ?_⟩, hl ▸ List.subset_append_right .., fun j n => ?_, ?_⟩
  · rw [hl, List.mem_append] at hx; exact hx.elim (fine x) (inv.2 x)
  · rw [view, view, hp, update_of_ne (Fin.val_ne_of_ne n), hd j n, funext (ht j n)]
  · rw [view, hp, update_self, hl]; exact p
theorem after_put {Post : α → View G → Log G → Prop} {r a e} (inv : Inv K Pb Pr s k) (fine : ∀ x ∈ e, Fine Pb Pr x)
    (p : Post r ⟨some a, s.disk i, fun x => k.token (i, x)⟩ (e ++ s.log)) : After (Inv K Pb Pr) i Post s k r (s.put i a e) k :=
  after_of inv rfl (fun _ _ => rfl) (fun _ _ _ => rfl) rfl inv.1 fine p
theorem after_write {Post : α → View G → Log G → Prop} {r k' a l e} (inv : Inv K Pb Pr s k) (hi : a.i = i) (hd : s.disk a.i = a.last)
    (ht : ∀ j : Party G, j ≠ i → ∀ x, k'.token (j, x) = k.token (j, x)) (hK : K k') (fine : Fine Pb Pr (e (l :: a.last)))
    (p : Post r ⟨some { a with last := l :: a.last }, l :: a.last, fun x => k'.token (i, x)⟩ (e (l :: a.last) :: s.log)) :
    After (Inv K Pb Pr) i Post s k r (s.write Book.all i a l e) k' := by
  subst hi
  rw [Book.State.write, if_pos fun _ => hd]
  exact after_of inv rfl (fun j n => update_of_ne n ..) ht rfl hK (by simpa using fine) (by simpa using p)
theorem held_hold (a : Proc G) (rid h) : (a.hold rid h).held rid = h := by simp [Book.Proc.hold]
theorem within_eq {p x f a} (ok : Ok s x) (h : s.procs p = some a) : within s p x f = f a := by rw [within, if_pos ok, h]; rfl

theorem run_start (inv : Inv K Pb Pr s k) (hi : i ∉ G.C) (hd : s.disk i = sv) :
    Runs g tr (call (Move.start i i)) s k (After (Inv K Pb Pr) i (fun _ v _ => At i v sv fun _ => True) s k) := by
  refine runs_call (vault_pure ?_)
  rw [if_pos (show Ok s (.start i i) from hi)]
  exact after_put inv (by simp) ⟨_, rfl, rfl, hd, hd, trivial⟩
theorem run_hello (inv : Inv K Pb Pr s k) {P} (h : At i (view s k i) sv P) :
    Runs g tr (call (Move.hello i)) s k (After (Inv K Pb Pr) i (fun _ v _ => At i v sv (·.nonce ≠ none)) s k) := by
  obtain ⟨a, (ha : s.procs i = _), hi, hl, hd, -⟩ := h
  refine runs_call (vault_bind (vault_sample fun x _ => ?_))
  rw [within_eq (by simp [Ok, Book.Ok, ha]) ha]
  refine vault_pure ?_
  simp only [next, Book.next, ha, Option.elim]
  exact after_put inv (by simp [Fine]) ⟨_, rfl, hi, hl, hd, by simp⟩
theorem run_admit (inv : Inv K Pb Pr s k) {b tk rep tag} (h : At i (view s k i) sv (Has b false tk rep))
    (ht : ∀ j ∈ b.M.erase i, cellAt g k.key (.word (.dealt b.rid j i)) = tag j) :
    Runs g tr (call (Move.admit i b.rid true tag)) s k (After (Inv K Pb Pr) i (fun _ v _ => At i v sv (Has b true tk rep)) s k) := by
  obtain ⟨a, (ha : s.procs i = _), rfl, hl, hd, h, hh, rfl, -, rfl, rfl⟩ := h
  refine runs_call ?_
  rw [step, within_eq (by simp [Ok, Book.Ok, ha, hh]) ha, hh]
  refine vault_bind ((det_allTrue ht).vault ?_)
  rw [if_pos trivial]
  refine vault_pure ?_
  simp only [next, Book.next, Book.State.onHeld, ha, hh, Option.elim]
  exact after_put inv (by simp [Fine]) ⟨_, rfl, rfl, hl, hd, _, held_hold .., rfl, rfl, rfl, rfl⟩
theorem run_reveal (inv : Inv K Pb Pr s k) {b : Batch G} {rep msg L sum} (h : At i (view s k i) sv (Has b true (some ⟨L i, none⟩) rep))
    {rq : Request G} (e : rq = ⟨b.rid, 0, L, take 64 (hashAt g (tr ++ msg)), sum⟩) (pr : Pr rq) :
    Runs g tr (call (Move.reveal i msg b.rid 0 L sum)) s k (After (Inv K Pb Pr) i (fun r v l =>
      At i v sv (Has b true (some ⟨L i, some rq⟩) rep) ∧ .bound i b msg rq ∈ l ∧ (r.getD {}).opening = (k.token (i, b.rid, 0, i)).2) s k) := by
  obtain ⟨a, (ha : s.procs i = _), rfl, hl, hd, h, hh, rfl, hr, ht, rfl⟩ := h
  subst e
  refine runs_call (vault_bind ((det_hash _).vault ?_))
  dsimp only
  rw [within_eq (by simp [Ok, Book.Ok, ha, hh, hr, ht]) ha, hh]
  refine vault_bind ((det_call rfl).vault (vault_pure ?_))
  simp only [next, Book.next, Book.State.onHeld, ha, hh, Option.elim]
  exact after_put inv (by simpa [Fine] using pr)
    ⟨⟨_, rfl, rfl, hl, hd, _, held_hold .., rfl, hr, by simp, rfl⟩, List.mem_cons_self, rfl⟩
theorem run_answer (inv : Inv K Pb Pr s k) {b : Batch G} {rep cm rq sd c z} (h : At i (view s k i) sv (Has b true (some ⟨cm, some rq⟩) rep))
    (e : answerAt g i i (shape b) rq sd k = some (c, z)) :
    Runs g tr (call (Move.answer i b.rid 0 sd)) s k (After (Inv K Pb Pr) i (fun r v l => At i v sv (Has b true none (rep + G.load c)) ∧
      .answered i rq (G.load c) ∈ l ∧ (r.getD {}).response = if G.Peak c then some z else none) s k) := by
  obtain ⟨a, (ha : s.procs i = _), rfl, hl, hd, h, hh, rfl, hr, ht, rfl⟩ := h
  refine runs_call ?_
  rw [step, within_eq (by simp [Ok, Book.Ok, ha, hh, ht]) ha, hh]
  simp only [Option.elim, ht, Option.bind_some]
  refine vault_bind ((det_call (fixed_answer ..)).vault (vault_pure ?_))
  simp only [next, Book.next, Book.State.onHeld, ha, hh, ht, e, Option.elim, Option.bind_some, Option.map_some]
  refine after_put inv (by simp [Fine]) ⟨⟨_, rfl, rfl, hl, hd, _, held_hold .., rfl, hr, by simp, rfl⟩, List.mem_cons_self, ?_⟩
  by_cases p : G.Peak c <;> simp [p, Option.filter]
theorem closing_eq {h : Book.Held G.N Dig (Fin 128) (Bytes × Pad G.b)} (one : h.b.K = 1) (ht : h.token 0 = none) :
    h.closing G.board Book.all = fun j => h.report j ⌈/⌉ 2 ^ 16 := by
  funext j; simp [Book.Held.closing, one, ht, Setting.board, filter_singleton]
theorem run_close (inv : Inv K Pb Pr s k) {b : Batch G} {rep} (h : At i (view s k i) sv (Has b true none rep)) (one : b.K = 1) (hi : i ∈ b.S) :
    Runs g tr (call (Move.close i b.rid)) s k (After (Inv K Pb Pr) i (fun r v _ => At i v sv (fun _ => True) ∧
      ∀ j, cellAt g k.key (.word (.report b.rid i j fun n => rep n ⌈/⌉ 2 ^ 16)) = (r.getD {}).tag j) s k) := by
  obtain ⟨a, (ha : s.procs i = _), rfl, hl, hd, h, hh, rfl, hr, ht, rfl⟩ := h
  refine runs_call ?_
  rw [step, within_eq (by simp [Ok, Book.Ok, ha, hh, hi]) ha, hh]
  refine vault_bind ((Det.row fun j => det_tag (.report h.b.rid a.i j _)).vault (vault_pure ?_))
  simp only [next, Book.next, Book.State.onHeld, ha, hh, Option.elim]
  exact after_put inv (by simp [Fine]) ⟨⟨_, rfl, rfl, hl, hd, trivial⟩, fun j => by rw [← closing_eq one ht]; simp⟩
theorem run_settle (inv : Inv K Pb Pr s k) {t : Book.Triple G.N Dig} {P rep tag} (h : At i (view s k i) (⟨0, insert t ∅⟩ :: sv) P)
    (hf : G.f < #t.S) (ht : ∀ j ∈ t.S, cellAt g k.key (.word (.report t.rid j i (rep j))) = tag j) :
    Runs g tr (call (Move.settle i t (some (t.S, rep)) tag)) s k (After (Inv K Pb Pr) i (fun _ v _ =>
      v.disk.head? = some ⟨fun n => min (2 ^ 16 * t.S.sup (rep · n)) (G.P * 2 ^ 32 * t.K), ∅⟩) s k) := by
  obtain ⟨a, (ha : s.procs i = _), rfl, hl, (hd : s.disk a.i = _), -⟩ := h
  refine runs_call ?_
  rw [step, within_eq (by simpa [Ok, Book.Ok, ha, Book.Proc.led, hl, Setting.board] using hf) ha]
  refine vault_bind ((det_allTrue ht).vault ?_)
  rw [if_pos trivial]
  refine vault_pure ?_
  simp only [next, Book.next, ha, Option.elim]
  refine after_write inv rfl (hd.trans hl.symm) (fun _ _ _ => rfl) inv.1 trivial ?_
  have e : Book.settled G.board Book.all t (some (t.S, rep)) = fun n => min (2 ^ 16 * t.S.sup (rep · n)) (G.P * 2 ^ 32 * t.K) := rfl
  simp [Book.Proc.led, hl, e]

/-! ## Deal -/
variable (g) in
/-- What party `i` sends for the one place of `b`, with the piece `y`. A signer keeps the piece and its opening in a token. -/
def Made (k : Secrets G) (b : Batch G) (i : Party G) (y : Pair) (out : Dig × Pad G.b × Share G) (tok : Label G → Share G × Seed) : Prop :=
  y ∈ Set.range G.draw ∧ if i ∈ b.S then ∃ sd, tok (b.rid, 0, i) = (modp y.1, sd) ∧
    out = ((g (.com (b.rid, 0, i) sd)).1, enc G.b (image k.A y) + (g (.com (b.rid, 0, i) sd)).2, 0)
  else out = (0, enc G.b (image k.A y), modp y.1 - ∑ j ∈ b.S, cellAt g k.key (.hand (b.rid, 0, i) j))
/-- The matrix, the shares and the keys are those of `k₀`. -/
def Same (k₀ k : Secrets G) : Prop := k.A = k₀.A ∧ k.share = k₀.share ∧ k.key = k₀.key
theorem vault_made (b : Batch G) : Vault g (made i i b 0) k fun out k' => Same k k' ∧
    (∀ j : Party G, j ≠ i → ∀ x, k'.token (j, x) = k.token (j, x)) ∧ ∃ y, Made g k b i y out fun x => k'.token (i, x) := by
  rw [made]
  split_ifs with m
  · refine vault_map fun r hr => ?_
    rw [serve_call] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨sd, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine ⟨⟨rfl, rfl, rfl⟩, fun j n x => update_of_ne (fun e => n (Fin.ext (congrArg Prod.fst e))) .., y, ⟨v, hv⟩, ?_⟩
    rw [if_pos m]
    exact ⟨sd, update_self .., rfl⟩
  · exact vault_map ((det_call (fixed_lend ..)).vault ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl, _, ⟨_, rfl⟩, by rw [if_neg m]; rfl⟩)
theorem run_deal {k₀} (inv : Inv (Same k₀) Pb Pr s k) {M S n} {b : Batch G} (e : b = ⟨⟨M, S, 1, n, .empty⟩, g (.order ⟨M, S, 1, n, .empty⟩)⟩)
    (h : At i (view s k i) [.empty] (·.nonce = some (n i))) (ok : Ready G M S) (hi : i ∈ M) (pb : Pb b) :
    Runs g tr (call (Move.deal i ⟨M, S, 1, n, .empty⟩ false)) s k (After (Inv (Same k₀) Pb Pr) i (fun r v l =>
      At i v [⟨0, insert b.triple ∅⟩, .empty] (Has b false (if i ∈ S then some ⟨((r.getD {}).place 0).1, none⟩ else none) 0) ∧
      (∃ sv o, .dealt i b sv o ∈ l) ∧ (∀ j ∈ M.erase i, cellAt g k₀.key (.word (.dealt b.rid i j)) = (r.getD {}).tag j) ∧
      ∃ y, Made g k₀ b i y ((r.getD {}).place 0) v.tok) s k) := by
  obtain ⟨a, (ha : s.procs i = _), rfl, hl, (hd : s.disk a.i = _), hn⟩ := h
  obtain ⟨⟨-, -, most, room⟩, hM, hS, sub, -⟩ := ok
  have R : G.board.Room b.toOrder := fun j => by
    simpa [e, Book.Ledger.empty, Setting.board] using room
  have ok : Ok s (.deal a.i b false 0) := ⟨a, ha, by simpa [e, Book.Board.Shape, Book.Ledger.empty, Setting.board] using ⟨hM, hS, sub, most⟩,
    e ▸ hi, e ▸ hn, fun _ j => by simp [Book.Proc.led, hl, e], fun _ => by simp [Book.Proc.led, hl, e]⟩
  have dl : Book.Deals G.board Book.all s a.i b := ⟨fun _ => R, fun a' h' _ => by cases ha.symm.trans h'; exact hd.trans hl.symm⟩
  refine runs_call (vault_bind ((det_ask _).vault ?_))
  dsimp only
  have er : g (.order ⟨M, S, 1, n, .empty⟩) = b.rid := by rw [e]
  rw [← e, within_eq ok ha, if_pos dl, er]
  refine vault_bind (vault_bind ((vault_made b).mono fun out k' ⟨same, fr, y, hy⟩ => vault_bind (vault_pure (vault_pure ?_))))
  refine vault_bind ((Det.row fun j => det_tag (.dealt b.rid a.i j)).vault (vault_pure ?_))
  obtain ⟨⟨e₁, e₂, e₃⟩, -⟩ := id inv
  simp only [next, Book.next, ha, Option.elim]
  rw [if_pos fun _ => R]
  refine after_write inv rfl (hd.trans hl.symm) fr ⟨same.1.trans e₁, same.2.1.trans e₂, same.2.2.trans e₃⟩ pb
    ⟨⟨_, rfl, rfl, ?_, ?_, _, held_hold .., rfl, rfl, ?_, rfl⟩, ⟨_, _, List.mem_cons_self⟩, fun j hj => ?_, y, ?_⟩
  · simp [Book.Proc.hold, hl, e, Book.Ledger.empty]
  · simp [Book.Proc.hold, hl, e, Book.Ledger.empty]
  · simp [e]
  · simp only [Option.getD_some, if_pos hj, same.2.2, e₃]
  · show Made g k₀ b a.i y out _
    simpa only [Made, e₁, e₃] using hy
end HelpedWhiteout.Wit
