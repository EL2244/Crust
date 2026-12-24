import Refine.OgiveGame.Proof.Opens.Take
/-! # Open -/
noncomputable section
namespace Refine.Ogive.Play.Opens
open Classical Function
open Common hiding part
open Fips204 (part)
open Common.Hop (eval eval_each eval_map)
open _root_.Ogive (Ora Code Hash Key Salt Seats below sdOf)

theorem cut {α : Type} (b : List α) (a m n : ℕ) : b.drop a = part b a m ++ part b (a + m) n ++ b.drop (a + m + n) := by
  simp only [part, ← List.drop_drop, List.append_assoc, List.take_append_drop]
theorem cut_eq {α : Type} {b x y z : List α} {a m n : ℕ} (h : b.drop a = x ++ y ++ z) (hx : x.length = m) (hy : y.length = n) :
    part b a m = x ∧ part b (a + m) n = y ∧ b.drop (a + m + n) = z := by
  subst hx hy
  simp only [part, ← List.drop_drop, h, List.append_assoc, List.take_left', List.drop_left', and_self]

variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y}
/-- Open in the model of each form, and a pool that has taken its link string. -/
def openM : {f : Shape} → {Y : Setup f} → Y.Party → Kept Y → Hash → ℕ → ℕ → (Fin f.places → Hash) → (Fin 64 → Y.Γ.ρ.Wrap) → Option Key →
    Code f Y.Γ (Option (Salt × (Fin f.places → Salt)) × Kept Y)
  | .three, _, i, k, pid, a, c, cm, sum, _ => Ogive.open i k pid a c cm sum
  | .pairs _, _, i, k, pid, a, c, cm, sum, lk => Ogive.Pairs.open pid i k a c cm sum (lk.getD 0)
def linked : {f : Shape} → {Y : Setup f} → Held Y → Key → Held Y
  | .three, _, P, _ => P | .pairs _, _, P, z => { P with more.string := some z }
set_option maxRecDepth 4000 in
theorem eval_openM {x : Pool} {pid P} (hP : k.pools pid = some P) (p : PoolIs W i x pid P) {lk : Option Key}
    (hl : lk.isSome ↔ f ≠ .three) (a c cm sum) : let r := eval W.g (Ogive.open i k pid a c cm sum)
    eval W.g (openM i k pid a c cm sum lk) = if f = .three ∨ x.link = none ∨ lk.elim [] bits = x.taken then
      (r.1, if r.1.isSome then lk.elim r.2 fun z => r.2.setPool pid (linked P z) else r.2) else (none, k.setBlock (pid, a) none) := by
  intro r
  rcases f with _ | slots
  · rw [if_pos (.inl rfl)]
    cases lk with
    | none => exact Prod.ext rfl (ite_self _).symm
    | some _ => exact absurd rfl (hl.1 rfl)
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 (hl.2 nofun)
  have e : (_root_.Ogive.Form.pairs slots = .three ∨ x.link = none ∨ (some z).elim [] bits = x.taken) ↔ P.more.string.getD z = z := by
    rw [p.more.2.2.2.1, p.more.2.2.2.2, Option.map_eq_none_iff, Option.elim_some, bits_inj]
    cases P.more.string <;> simp [eq_comm]
  rw [openM, Ogive.Pairs.open, hP, Option.filter_some, Option.getD_some]
  by_cases c : P.more.string.getD z = z
  · rw [if_pos (e.2 c), if_pos (decide_eq_true c), Option.elim_some, eval_map]; rfl
  · rw [if_neg (mt e.1 c), if_neg (by simpa using c)]; rfl
theorem took (H : Holds W i K k) {x : Pool} {pid P} (p : PoolIs W i x pid P) (hf : f ≠ .three) (z : Key) : Alike P (linked P z) ∧
    PoolIs W i { x with link := some (xor (linkPad (W.K.φ W.g 0) K.s x x.mate) (bits z)), taken := bits z } pid (linked P z) := by
  rcases f with _ | slots
  · exact absurd rfl hf
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, p.names, p.set, p.counts, p.links, p.more.1, p.more.2.1, p.more.2.2.1, ?_, rfl⟩
  have mate : x.mate = (P.S (Ogive.Pairs.mateOf P.p)).val + 1 := by
    rw [Pool.mate, p.set.2.2.1, p.set.2.2.2.1, show P.p.val ^^^ 2 = (Ogive.Pairs.mateOf P.p).val from
      (by decide : ∀ l : Fin 4, l.val ^^^ 2 = (Ogive.Pairs.mateOf l).val) _, ofFn_get]
  have e := (W.K.reads W.g 0 W.drawn).2 (.link (P.S (Ogive.Pairs.mateOf P.p)) (P.S P.p) pid)
  refine congrArg some ?_
  rw [linkPad, H.signer.2.2.1, mate, keyName_comm, p.names.2.2.1, ← p.set.2.2.2.2, show Fns.F .. = _ from e, xor_bits, add_comm]
  rfl
/-- A later Open on the taken string leaves the pool as the first one left it. -/
theorem retook (H : Holds W i K k) {x : Pool} {pid P} (p : PoolIs W i x pid P) (hf : f ≠ .three) {z : Key} (n : x.link ≠ none) (e : bits z = x.taken) :
    { x with link := some (xor (linkPad (W.K.φ W.g 0) K.s x x.mate) (bits z)), taken := bits z } = x := by
  have now := (took H p hf z).2
  rcases f with _ | slots
  · exact absurd rfl hf
  have l := p.more.2.2.2.1
  have s := p.more.2.2.2.2
  cases o : P.more.string with
  | none => rw [o] at l; exact absurd l n
  | some w =>
    rw [o] at l s
    obtain rfl : z = w := bits_injective (e.trans s)
    have : some (xor (linkPad (W.K.φ W.g 0) K.s x x.mate) (bits z)) = x.link := now.more.2.2.2.1.trans l.symm
    rw [this, e]

variable {Q σ : Type} {R : Q → Type} {h : (x : Ora f Y.Γ ⊕ Q) → σ → Code f Y.Γ (Two Ora.Reply R x × σ)}
set_option maxRecDepth 4000 in
theorem opens_same (H : Holds W i K k) (T : Tidy K) (hh : Answers h) (w : Wire Y R) (s : σ) (put : Bool → Kept Y → σ) (b : Bytes)
    (hw : ∀ cm sum lk, let pid := pidIn K (b.take 16); let r := eval W.g (openM i k pid (num b 16 2) (num b 18 1) cm sum lk)
      eval W.g ((w.open pid (num b 16 2) (num b 18 1) cm sum lk).serve h s) = (r.1, put r.1.isSome r.2)) :
    let z := eval W.g ((opens w (bare K) b).serve h s); let y := said (K.open (W.K.φ W.g 0) b)
    z.1 = (y.1, bare y.2) ∧ ((y.1 = none ∧ z.2 = s ∧ Holds W i y.2 k) ∨ ∃ k', z.2 = put y.1.isSome k' ∧ Holds W i y.2 k') := by
  unfold opens Keeper.open
  rcases onBlock_bare K b with ⟨e, t1, t2⟩ | ⟨y, rest, len, perm, sub, e1, e2, t1, t2⟩
  · rw [t1, t2]; exact ⟨rfl, .inl ⟨rfl, rfl, H⟩⟩
  obtain ⟨pid, P, has, c1, c2, cj, esd, ecm, dl, dr, st⟩ := H.blocks y (perm.symm.subset (by simp))
  obtain ⟨q, eq⟩ := has.found
  have p := has.at T.pools eq
  have left : Holds W i { K with blocks := rest } k := H.sub sub.subset (fun _ => id) fun _ => id
  rw [t1, t2, eq, ok_bind, ok_bind]
  dsimp only [bareB]
  by_cases c : (readHead b).2.2 = y.count ∧ y.opened = none
  swap; · rw [need_neg c]; exact ⟨rfl, .inl ⟨rfl, rfl, left⟩⟩
  have kb : k.blocks (pid, y.first) = some (.committed y.count) := by
    rcases st with ⟨-, kb⟩ | ⟨_, _, _, -, o, -⟩
    · exact kb
    · rw [c.2] at o; cases o
  have G : K.s.g.τ = Y.τ := by rw [H.signer.1]; rfl
  have row : K.s.g.τ.row.h = Y.ρ.h := by rw [G]; rfl
  rw [need_pos c]
  simp only [c.1, ok_bind, p.set.2.2.1, List.length_ofFn, H.form, row]
  generalize e : anyOf (α := (Fin f.places → Hash) × (Fin 64 → Y.Γ.ρ.Wrap) × Option Key) _ = o
  rcases o with _ | ⟨cm, sum, lk⟩
  · generalize et : (need _ Why.malformed >>= _ : Step (Keeper × Bytes)) = r
    rcases r with _ | r
    · exact ⟨rfl, .inl ⟨rfl, rfl, left⟩⟩
    simp only [Single.bind_ok, Single.need_ok] at et
    obtain ⟨-, l, -, -, -, -, v, hv, -⟩ := et
    obtain ⟨sum, sb, es, -⟩ := readSums_ok W.fit c2 G hv
    obtain ⟨cm, ec⟩ := joined_surj (n := 512) (m := f.places) (k := 64) (b := part b 19 (64 * f.places)) rfl (by
      rw [part, List.length_take, List.length_drop]; omega)
    refine (anyOf_none.1 e ?_ ?_).elim
    · exact (cm, sum, if formOf f = .three then none else anyOf (bits · = b.drop (19 + 64 * f.places + 2 * y.count * Y.ρ.h)))
    refine ⟨sb, ?_⟩
    dsimp only
    rw [Ne, ← formOf_three, ec, ← es, cut b 19 (64 * f.places) (2 * y.count * Y.ρ.h)]
    split at l
    · rw [if_pos ‹_›]
      exact ⟨iff_of_false nofun (not_not_intro ‹_›), congrArg _ (List.drop_eq_nil_of_le (by omega))⟩
    · obtain ⟨z, hz⟩ := bits_surj (n := 256) (b := b.drop (19 + 64 * f.places + 2 * y.count * Y.ρ.h)) (by rw [List.length_drop]; omega)
      rw [if_neg ‹_›, anyOf_eq (p := fun x : Key => bits x = _) hz fun _ e => bits_injective (e.trans hz.symm)]
      exact ⟨iff_of_true rfl ‹_›, congrArg _ hz.symm⟩
  obtain ⟨sb, hl, eb⟩ := anyOf_spec e
  dsimp only at sb hl eb
  obtain ⟨p1, p2, p3⟩ := cut_eq eb (joined_length cm) (sumBytes_length W.fit c2 sum)
  have l : b.length = 19 + 64 * f.places + 2 * y.count * Y.ρ.h + if formOf f = .three then 0 else 32 := by
    have := congrArg List.length eb
    rw [List.length_drop, List.length_append, List.length_append, joined_length, sumBytes_length W.fit c2] at this
    cases lk with
    | none => rw [if_pos (formOf_three.2 (not_not.1 (mt hl.2 nofun)))]; simp at this; omega
    | some z => rw [if_neg (mt formOf_three.1 (hl.1 rfl))]; simp at this; omega
  have J := p.counts
  have hp : hashOf (bare { K with blocks := rest }).pools[q]!.pid = pid := by rw [bare_at]; exact p.names.2.2.1 ▸ hashOf_bits pid
  have M := hw cm sum lk
  dsimp only at M
  rw [show pidIn K (b.take 16) = pid from (congrArg (pidIn K) e1).symm.trans (has.pidIn T.pools), show num b 16 2 = y.first from e2.symm, show num b 18 1 = y.count from c.1,
    eval_openM has.1 p hl, eval_open W.g i k pid y.first y.count has.1] at M
  dsimp only at M
  have ct : content (W.K.φ W.g 0) K.s.g (bits pid) (seats P.S) y.first y.count (joined cm) (sumBytes y.count sum) =
      bits (W.g (.inr (.inl (.content pid P.S y.first y.count cm sum))) : Hash) := by
    rw [H.signer.1]; exact (W.K.reads W.g 0 W.drawn).1 (.content pid P.S y.first y.count cm sum) p.set.1 (by omega) c2 sb
  have set : (bare { K with blocks := rest }).pools[q]!.set = seats P.S := by rw [bare_at]; exact p.set.2.1
  rw [need_pos l, show part b 19 (64 * f.places) = _ from p1, show part b (19 + 64 * f.places) _ = _ from p2,
    show b.drop (19 + 64 * f.places + _) = _ from p3, p.set.2.2.2.1, part_joined (k := 64) cm rfl, ecm, readSums_sumBytes W.fit c2 G, set,
    seatsOf_seats W.fit p.set.1]
  simp only [must_some, ok_bind, pure_eq, unless_ok, onPass_ok, bits_inj, p.names.2.2.1, p.set.2.1, ct]
  rw [hp]
  by_cases pass : cm P.p = (W.g (.inr (.inl (.commit pid y.first y.count i (eval W.g (sdOf (f := f) i pid y.first y.count)))))).1
  swap
  · rw [if_neg (show ¬ (_ ∧ _ ∧ _) from fun u => pass u.2.2)] at M
    replace M := M.trans (show _ = (none, put false (k.setBlock (pid, y.first) none)) by split <;> rfl)
    rw [need_neg pass, ev_onReply_none _ _ _ _ M]
    exact ⟨rfl, .inr ⟨_, rfl, H.setBlock T perm has.name none⟩⟩
  have fit : (formOf f = .three ∨ (formOf f ≠ .three ∧ K.pools[q]!.link = none) ∨ lk.elim [] bits = K.pools[q]!.taken) ↔
      (f = .three ∨ K.pools[q]!.link = none ∨ lk.elim [] bits = K.pools[q]!.taken) := by rw [Ne, formOf_three]; tauto
  by_cases fits : f = .three ∨ K.pools[q]!.link = none ∨ lk.elim [] bits = K.pools[q]!.taken
  swap
  · rw [if_neg fits] at M
    rw [need_pos pass, ok_bind, need_neg (mt fit.1 fits), ev_onReply_none _ _ _ _ M]
    exact ⟨rfl, .inr ⟨_, rfl, H.setBlock T perm has.name none⟩⟩
  rw [if_pos fits, if_pos ⟨kb, sb, pass⟩] at M
  have still (e : lk = none) : ¬ (formOf f ≠ .three ∧ K.pools[q]!.link = none) := fun c => by
    have := hl.2 (mt formOf_three.2 c.1); rw [e] at this; cases this
  have pools (z : Key) (e : lk = some z) (x' : Pool) (hx : x' = { K.pools[q]! with
      link := some (xor (linkPad (W.K.φ W.g 0) K.s K.pools[q]! K.pools[q]!.mate) (bits z)), taken := bits z }) :
      (if formOf f ≠ .three ∧ K.pools[q]!.link = none then K.pools.set q x' else K.pools) = K.pools.set q x' := by
    subst e hx
    have hf := hl.1 rfl
    split
    · rfl
    · rename_i c
      have n : K.pools[q]!.link ≠ none := fun n => c ⟨mt formOf_three.1 hf, n⟩
      rw [retook H p hf n ((fits.resolve_left hf).resolve_left n), getElem!_pos K.pools q (Single.pool_ok eq).1, List.set_getElem_self]
  rw [need_pos pass, ok_bind, need_pos (fit.2 fits), ev_onReply_some _ _ _ _ M, ev_bind, ev_openly _ hh (.H _), ev_pure, eval_H, ok_bind, unless_ok, said, esd]
  have block := H.setBlock T perm has.name (some (.opened y.count cm sum (W.g (.inr (.inl (.content pid P.S y.first y.count cm sum))))))
  have new {K' k' P'} (has' : Has W i K' k' y.pool pid P') (a : Alike P P') (kb' : k'.blocks (pid, y.first) = some (.opened y.count cm sum
      (W.g (.inr (.inl (.content pid P.S y.first y.count cm sum)))))) : BlockIs W i K' k' { y with
        opened := some (joined cm, sumVals y.count sum, bits (W.g (.inr (.inl (.content pid P.S y.first y.count cm sum))) : Hash)) } :=
    ⟨pid, P', has', c1, c2, a.fields.2.2.2 ▸ cj, esd, ecm, dl, fun m hm => (dr m hm).alike a, .inr ⟨cm, sum, _, sb, rfl, kb'⟩⟩
  have reply := gates (W.K.reads W.g 0 W.drawn) H.signer.2.1 H.signer.2.2.1 P.S P.p (eval W.g (sdOf (f := f) i pid y.first y.count))
    (W.g (.inr (.inl (.content pid P.S y.first y.count cm sum))))
  refine ⟨Prod.ext (congrArg some ?_) ?_, .inr ⟨_, rfl, ?_⟩⟩
  · rw [show (bare { K with blocks := rest }).pools[q]!.p = P.p by rw [bare_at]; exact p.set.2.2.2.1]
    exact reply.symm
  · cases lk with
    | none => rw [if_neg (still rfl)]; simp only [bare, List.map_append]; rfl
    | some z =>
      rw [bare_at, ← p.names.2.2.1, ← p.set.2.1, ← p.set.2.2.1, ← p.set.2.2.2.1]
      erw [pools z rfl _ rfl]
      simp only [bare, List.map_append, List.map_set]; rfl
  · rw [← ecm, ← esd]
    cases lk with
    | none =>
      rw [if_neg (still rfl)]
      exact block.snocBlock (new (k' := k.setBlock (pid, y.first) _) (has.same rfl rfl) (.refl P) (update_self ..))
    | some z =>
      obtain ⟨a, px⟩ := took H p (hl.1 rfl) z
      rw [← p.names.2.2.1, ← p.set.2.1, ← p.set.2.2.1, ← p.set.2.2.2.1]
      erw [pools z rfl _ rfl]
      exact (block.setPool T.pools (has.same rfl rfl) eq px a).snocBlock
        (new (Carry.set (keep := fun _ => True) T.pools has eq rfl rfl px a).1 a (update_self ..))
end Refine.Ogive.Play.Opens
