import LedgerRules.StreamingAllGames
/-! An empty ask does not sync: a sibling leaf in the discarded block of birth follows from nothing that the wallet holds. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop} {a : Arch W (Hs.S W)} (c : Closed o Q) (pl : PubLaw o P Hs) (h : ArchOk o P Hs a)
  (lv : ∀ l ∈ a.leaves, Q (ChainCircuits.root o DomainTagNumber.nd P.dI l)) (vw : ViewQ Q a.views)
include c h pl lv vw
theorem ArchOk.ancR (n : Nat) : ∀ an, a.ancs[n]? = some an → AncQ Q an := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro an e
    obtain ⟨_, e1, ⟨sn, r, e2⟩, e3⟩ := h.spec.anc.opn n an e
    have k : ∀ w, w ∈ oldOf o P a.ancs n ∨ w ∈ spOf o P a.ancs n → Q w := fun w m =>
      let ⟨n', l, an', e', q⟩ := mem_sp h.spec.anc m; q ▸ c.word (ih n' l an' e')
    refine ⟨e1 ▸ c.root _ _ ?_, e2 ▸ pl.root c (pl.state c r (vw.take n)),
      e3 ▸ c.spW (c.root _ _ fun w m => k w (.inl m)) fun w m => k w (.inr m)⟩
    rw [map_take, h.root]; exact fun x m => forall_mem_map.2 lv x (mem_of_mem_take m)
theorem ArchOk.wordR {y} (m : y ∈ a.ancs) : Q (y.word o P) := c.word (h.ancR c pl lv vw _ y (h.spec.anc.idx m))
theorem ArchOk.stR : AllQ Q (dSt Hs.doc a.st).words := by
  have r : AllQ Q (a.views.map (·.root)) := h.root ▸ forall_mem_map.2 lv
  have k : ∀ p, AllQ Q ((a.ancs.filter p).map (·.word o P)) := fun _ =>
    forall_mem_map.2 fun y m => h.wordR c pl lv vw (mem_filter.1 m).1
  refine stQ_iff.2 ⟨h.spec.fr ▸ c.frOf _ _ r, fun x m => ?_, fun y m => ?_, pl.state c h.spec.run vw, ?_⟩
  · rw [h.spec.spf] at m
    exact (mem_append.1 m).elim (c.frOf _ _ (k _) x) fun m => Option.some.inj (mem_singleton.1 m) ▸ c.root _ _ (k _)
  · obtain ⟨⟨an, e, q⟩, _⟩ := h.spec.known.1 m; exact q ▸ h.wordR c pl lv vw (mem_of_getElem? e)
  · rw [h.spec.last]; split; simp
    refine forall_mem_append.2 ⟨fun x m => c.frOf DomainTagNumber.nd P.dH (fun y q => r y ?_) x (by simpa using m), fun x m => ?_⟩
    · exact mem_of_mem_take q
    · obtain ⟨an, e, q⟩ := mem_flatMap.1 m
      exact forall_mem_cons.2 ⟨(h.ancR c pl lv vw _ an (Option.mem_toList.1 e)).2.1, forall_mem_singleton.2 (c.root _ _ (k _))⟩ x q
end
def hasArg (S : List Term) : Term → Bool | .cons x r => S.contains x || hasArg S r | _ => false
/-- each word of S is a coin atom of index below 6, or a hash (no key, no message) of a word of S -/
def tight (S : List Term) : Bool := S.all fun | .h g a => g != 0 && g != DomainTagNumber.msg && hasArg S a | .coin k _ => k < 6 | _ => false
theorem tight_h {S g a} (t : tight S = true) (m : .h g a ∈ S) : (g ≠ 0 ∧ g ≠ DomainTagNumber.msg) ∧ hasArg S a = true := by simpa using all_eq_true.1 t _ m
theorem built_out {S K : List Term} (t : tight S = true) (k : ∀ x ∈ K, x ∉ S) (x : Term) :
    (Term.built K.contains false x = true → x ∉ S) ∧ (Term.built K.contains true x = true → hasArg S x = false) := by
  induction x with
  | cons a b i j => exact ⟨nofun, fun e => by
      have e := Bool.and_eq_true_iff.1 e
      simp only [hasArg, j.2 e.2, Bool.or_false]; simpa using i.1 e.1⟩
  | h g a i => exact ⟨fun e m => (Bool.or_eq_true_iff.1 e).elim (fun u => k _ (contains_iff_mem.1 u) m) (fun u => nomatch (tight_h t m).2.symm.trans (i.2 u)), fun _ => rfl⟩
  | coin a b => exact ⟨fun e => k _ (contains_iff_mem.1 e), fun _ => rfl⟩
  | _ => exact ⟨fun _ m => (nomatch all_eq_true.1 t _ m), fun _ => rfl⟩
theorem tight_closed {S lt} (t : tight S = true) : Closed (symOps lt) (· ∉ S) := ⟨fun _ xs q m => by
  have := (tight_h t m).2
  clear m; induction xs with
  | nil => cases this
  | cons x r i => exact (Bool.or_eq_true_iff.1 this).elim (fun u => q x (.head _) (contains_iff_mem.1 u)) (i fun y u => q y (.tail _ u)), fun _ m => nomatch all_eq_true.1 t _ m⟩
theorem runs_can {W} [DecidableEq W] {c : Core W} {E} {w : World c} {K held} : ∀ {st : Steps c} {tab}, (runSteps E w (some K) held tab st).isSome = true →
    (∀ y ∈ st, ∃ f x, y = .own f x) → ∀ f x, .own f x ∈ st → can E K (c.docWit x) = true
  | _ :: _, _, h, k, f, x, m => by
    obtain ⟨_, _, rfl⟩ := k _ (.head _)
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨_, g, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    rcases mem_cons.1 m with q | m
    · cases q; exact (Bool.and_eq_true_iff.1 (guard_some.1 g)).1
    · exact runs_can (Option.isSome_iff_exists.2 ⟨_, h⟩) (fun y u => k y (.tail _ u)) f x m
variable [Stream] {P : Par} {Hs : Hist} {em : Bool} {ac : List Acct}
/-- B holds m; the path of m in B meets S; pairs and root of B, the note and the keys of a do not -/
def hid (P : Par) (S : List Term) (B : Blk Term) (a : Acct) (m : Note Term) : Bool := let k := pak symOps box (.seed a.1) a.2
  tight S && B.leaves.contains (m.cm symOps) && (pathOf symOps DomainTagNumber.nd P.dI B.leaves (B.leaves.idxOf (m.cm symOps))).any (S.contains ·.2) && m.pk == k.pk symOps P &&
  (root symOps DomainTagNumber.nd P.dI B.leaves :: (B.view symOps P).pairs.flatMap (fun g => [g.2.1, g.2.2]) ++ [m.pk, m.psi, m.rcm, k.au, k.bl, k.nk, k.hk]).all (!S.contains ·)
theorem no_sweep (hP : P.Ok) (law : Sound symOps P Hs) (pl : PubLaw symOps P Hs) {w : World (nodeN P Hs em none Term symOps)} {n : Node (nodeN P Hs em none Term symOps)} {S B a m k dk τ}
    (cn : Chain symOps P Hs n.chain n.st) (e : n.chain = replicate k [] ++ [B]) (old : (recent _ n).length ≤ k) (hd : hid P S B a m = true) (t2 : 2 ≤ τ) :
    ¬ Sweeps (symEnv ac [] Term.lt) w n a m dk τ (some []) := by
  simp only [hid, Bool.and_eq_true, all_eq_true, any_eq_true, contains_iff_mem, Bool.not_eq_true', beq_iff_eq, ← Bool.not_eq_true] at hd
  obtain ⟨⟨⟨⟨t, mb⟩, z, mz, zs⟩, pk⟩, q⟩ := hd
  have c := tight_closed (lt := Term.lt) t
  obtain ⟨q0, q⟩ := forall_mem_cons.1 q; obtain ⟨q1, q2⟩ := forall_mem_append.1 q
  rintro ⟨p, pt, d1, p', D, ss, _, _, _, _, u1, u2, u3, -, -, u4, -⟩
  obtain ⟨-, y, pr, ru⟩ := u4 _ rfl
  obtain ⟨all, f, b⟩ := part_built (dk := ()) (low := fun _ => 0) (E := symEnv ac [] Term.lt) hP u1 (forall_mem_singleton.2 pk) (pl' := p') (.inr ⟨[], [0], (u2 :)⟩)
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 pr; obtain ⟨y, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨an, ws, -, hw, -, -, st⟩ := prove_inv symOps P Hs (k := y.1) (st := y.2) e2
  obtain ⟨A1, A2, A3⟩ := cn.arch
  have lf : (arch symOps P Hs n.chain).leaves = B.leaves :: replicate k [] := A3.trans ((congrArg (leaves symOps P) e).trans (by simp [leaves, Blk.leaves] : leaves symOps P (replicate k [] ++ [B]) = _))
  have l : 0 < ws.length := by have := (b.ok.wits_inv hw).1; have := (b.ok.cells_pos hP).1; omega
  obtain ⟨cl, pv, ex, rows, -, -, -, -, fd, -, ew⟩ := (b.ok.wits_inv hw).2 0 _ (getElem?_eq_getElem l)
  obtain ⟨i, r, rfl⟩ := exists_cons_of_length_pos b.ok.n.2.1
  have sp : i.1.sp = true := by
    have := b.outs.length_eq
    cases v : i.1.sp; simp [v, bOuts, sweepReq] at this; rfl
  obtain ⟨_, my, nt, -⟩ := b.spend (.head _) sp
  cases mem_singleton.1 my
  have mi : i ∈ chunk P (i :: r) 0 := by obtain ⟨j, v⟩ := Nat.exists_eq_add_one.2 hP.C.1; simp [chunk, v]
  have fi := fd i mi
  rw [fnd, if_pos sp, nt] at fi
  obtain ⟨j, -, -, v, ep⟩ := (archOk hP law _).find_eq fi
  rw [lf] at v ep; rw [findIdx_cons, contains_iff_mem.2 mb] at v; cases v
  have kn := runs_can ru (fun x u => by obtain ⟨_, _, rfl⟩ := mem_map.1 (st ▸ u); exact ⟨_, _, rfl⟩) _ _
    (st ▸ mem_map_of_mem ((mem_tabOf symOps P).2 ⟨0, _, getElem?_eq_getElem l, .inl rfl⟩))
  have fin : DQ (· ∉ S) (.tup 0 [dl dLW [], dVW ws[0].1]) → False := fun h => (dq_vw.1 (dq_tup.1 h _ (.tail _ (.head _)))).2.2.1 (mkPos symOps P p'.au i (paOf symOps P _ i))
      (by rw [ew]; exact mem_append_left _ (mem_map_of_mem mi)) z (Eq.subst (motive := (z ∈ ·)) ep.symm (mem_append_left _ mz)) zs
  refine fin fun x u => (built_out t ?_ x).1 (can_iff.1 kn x u)
  refine all_app (all_app (all_app (all_app (all_app nofun (all_app ?_ ?_)) (dq_note.2 ⟨q2 _ (by simp), q2 _ (by simp), q2 _ (by simp)⟩)) (dq_ws.2 fun x u => q2 x (.tail _ (.tail _ (.tail _ u))))) ?_) ?_
  · refine A1 ▸ (archOk hP law _).stR c pl (lf ▸ forall_mem_cons.2 ⟨q0, fun _ u => eq_of_mem_replicate u ▸ c.root _ _ nofun⟩) fun g u => ?_
    replace u : g ∈ acts (views symOps P (replicate k [] ++ [B])) := Eq.subst (motive := fun l => g ∈ acts l) (A2.trans (congrArg (views symOps P) e)) u
    have : g ∈ (B.view symOps P).pairs := by simpa [views, acts, Blk.view] using u
    exact ⟨q1 _ (mem_flatMap.2 ⟨g, this, .head _⟩), q1 _ (mem_flatMap.2 ⟨g, this, .tail _ (.head _)⟩)⟩
  · refine forall_mem_flatMap.2 fun x u => ?_
    have : x ∈ replicate k ([] : Blk Term) := (prefix_of_prefix_length_le (take_prefix _ _) (e ▸ prefix_append ..) (Nat.le_trans old (Nat.le_of_eq length_replicate.symm))).subset u
    cases eq_of_mem_replicate this; exact nofun
  · obtain ⟨x, g, u⟩ := Option.map_eq_some_iff.1 u3
    cases u; cases (Option.ite_none_right_eq_some.1 g).2
    refine (dq_dl (f := fun x : Term × Term => .ws [x.1, x.2])).2 fun x u => ?_
    cases mem_singleton.1 (mem_ite_nil_right.1 (mem_filter.1 u).1).2
    exact dq_ws.2 (forall_mem_cons.2 ⟨fun u => (tight_h t u).1.1 rfl, forall_mem_singleton.2 fun u => (tight_h t u).1.2 rfl⟩)
  · refine forall_mem_flatMap.2 fun x u => forall_mem_map.2 fun _ _ v => ?_
    have : 3 * x < 6 := of_decide_eq_true (all_eq_true.1 t _ v)
    simp at u; omega
end LedgerRules.ChainCircuits
