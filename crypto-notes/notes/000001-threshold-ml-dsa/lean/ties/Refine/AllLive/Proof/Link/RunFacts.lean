import Refine.AllLive.Proof.Link.RunTools
/-! # Reached sessions, what heads and tags name, and changed ones -/
noncomputable section
namespace AllLive.Tie.Linked
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer rows load)

theorem le16_one {x y : ℕ} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (e : le16 x = le16 y) : x = y := by
  have := congrArg number e
  rwa [le16, le16, number_le, number_le, Nat.mod_eq_of_lt (b := 256 ^ 2) hx, Nat.mod_eq_of_lt (b := 256 ^ 2) hy] at this
theorem headNames : HeadNames := fun n n' i i' k k' a a' v hi hi' hk hk' p p' => by
  have e : replyHead n i k a = replyHead n' i' k' a' :=
    (List.prefix_of_prefix_length_le p p' (by rw [replyHead, replyHead, first_len, first_len])).eq_of_length
      (by rw [replyHead, replyHead, first_len, first_len])
  refine (Classical.em _).imp_left (fun c : bs n ++ le16 i ++ [.ofNat 256 k] ++ a = bs n' ++ le16 i' ++ [.ofNat 256 k'] ++ a' => ?_) |>.imp_right
    fun c => ⟨c, e⟩
  obtain ⟨d, rfl⟩ := List.append_inj c (by simp [le16])
  obtain ⟨d, c3⟩ := List.append_inj' d rfl
  obtain ⟨c1, c2⟩ := List.append_inj' d (by simp [le16])
  have c3 := congrArg Fin.val (List.cons.inj c3).1
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at c3
  rw [bs_inj.1 c1, le16_one hi hi' c2, c3]
theorem slice_of {a b : Slice U8} (h : bytes a.val = bytes b.val) : a = b := Slice.ext _ _ (bytes_inj.1 h)
theorem whole {q : Slice U8} {h : Bytes} (p : h <+: bytes q.val) (l : h.length = 32) : bytes q.val = h ++ bytes (body q).val := by
  obtain ⟨t, e⟩ := p
  rw [(body_of e.symm l).1, e]

section
variable {φ : Fns} {O : Oracles} [all_live.Ext] {R : (r : Row) → Links r} {desk} (M : Claims φ O R)
  (D : CoordinatorClaims φ O R desk) (L : PartyHeads φ O R) (K : DeskHeads φ O R desk)
include M in
theorem read_ok {b g} (h : group.Group.read b = ok (.Ok g)) :
    ∃ r ∈ rows, ∃ rec : Record r, bytes b.val = recordBytes r rec ∧ (R r).group g rec := by
  have k := at_ok (M.read b) h
  by_contra no
  refine not_refused (k.1 fun r hr rec f e => no ?_)
  obtain ⟨_, ⟨⟩, hg, -⟩ := k.2 r hr rec f e
  exact ⟨r, hr, rec, e, hg⟩
include M L in
theorem load_ok {s n b p y} (h : link.Signer.load s n b p = ok (.Ok y)) : party.Signer.load s n b (untagged p) = ok (.Ok y.inner) ∧
    ∃ r ∈ rows, ∃ (rec : Record r) (j : r.Party), bytes b.val = recordBytes r rec ∧ n.val = j.val + 1 ∧
      ∃ a ∈ run (κ := φ) O (load rec j (dig s) (parcelOf r (bytes (untagged p).val))), (R r).signer y.inner a ∧
        bytes p.val = bytes (untagged p).val ++ recordTag (a.keys a.i) (a.i.val + 1) a.g.gid := by
  obtain ⟨x, e, t⟩ := (at_ok (L.load s n b p) h).ok
  have k := at_ok (M.load s n b _) e
  by_contra no
  refine not_refused (k.1 fun r hr rec f eb => no ?_)
  have k := k.2 r hr rec f eb
  split at k; · exact (not_refused k).elim
  split at k; · exact (not_refused k).elim
  dsimp only at k
  split at k; · exact (not_refused k).elim
  rename_i c _ _ a ea
  obtain ⟨_, ⟨⟩, sx, -⟩ := k
  have t := t r hr a sx
  split at t <;> cases t
  exact ⟨e, r, hr, rec, _, eb, by dsimp only; omega, a, ea, sx, ‹_›⟩
variable {r : Row} (hr : r ∈ rows) {rec : Record r} {g} (hg : (R r).group g rec)
include D K hr hg
theorem called {s : link.Session} {m} (h : Reached g s.inner m) : ∃ d, Called φ O R desk r s rec d g :=
  let ⟨d, hd, _⟩ := reached D hr hg h; ⟨d, hd, .inl ⟨hg, K.tests.2.2.2 r hr _ _ d g hd hg⟩⟩
omit [all_live.Ext] D K hr hg in
theorem turned {α β : Type} {s : link.Session} {ready k vs inner} {y : Res β × link.Session} {P : α → coordinator.Session → Prop}
    (t : Turn s ready k vs inner y P) (h : ∀ v s', P v s' → y.2.inner = s') : y.2 = s ∨ ∃ ws res, inner ws = ok (res, y.2.inner) := by
  unfold Turn at t
  split at t; · exact .inl (congrArg Prod.snd t)
  split at t; · exact .inl (congrArg Prod.snd t)
  obtain ⟨ws, v | e, s', -, ei, t⟩ := t
  exacts [.inr ⟨ws, _, h _ _ t ▸ ei⟩, .inr ⟨ws, _, by rw [t]; exact ei⟩]
theorem led {s m} (h : Led g s m) : Reached g s.inner m := by
  induction h with
  | committed e =>
    have k := at_ok (K.committed r hr g rec hg _ _) e
    split at k; · cases k
    split at k; · cases k
    obtain ⟨ws, -, k⟩ := k
    obtain ⟨s, e, _, ⟨⟩, rfl, -⟩ := k.ok
    exact .committed e
  | reveal _ e ih =>
    obtain ⟨d, c⟩ := called D K hr hg ih
    obtain ⟨v | _, s', ei, k⟩ := at_ok (K.reveal r hr _ rec d g c _ _) e
    · obtain ⟨_, _, ⟨⟩, -⟩ := k; exact .reveal ih ei
    · cases k
  | refused _ e ih =>
    obtain ⟨d, c⟩ := called D K hr hg ih
    obtain ⟨v | _, s', ei, k⟩ := at_ok (K.reveal r hr _ rec d g c _ _) e
    · obtain ⟨_, _, ⟨⟩, -⟩ := k
    · cases k; exact .refused ih ei
  | revealed _ e ih =>
    obtain ⟨d, c⟩ := called D K hr hg ih
    have t := at_ok (K.revealed r hr _ rec d g c _) e
    obtain rfl | ⟨_, _, ei⟩ := turned t fun _ _ ⟨_, k, _⟩ => by rw [k]
    exacts [ih, .revealed ih ei]
  | flagged _ e ih =>
    obtain ⟨d, c⟩ := called D K hr hg ih
    have t := at_ok (K.flagged r hr _ rec d g c _) e
    obtain rfl | ⟨_, _, ei⟩ := turned t (by
      rintro (_ | _) _ k
      · rw [k]
      · rw [k.choose_spec.1])
    exacts [ih, .flagged ih ei]
  | responded _ e ih =>
    obtain ⟨d, c⟩ := called D K hr hg ih
    have t := at_ok (K.responded r hr _ rec d g c _) e
    obtain rfl | ⟨_, _, ei⟩ := turned t fun _ _ k => by rw [k]
    exacts [ih, .responded ih ei]
end

theorem outputs (h : Wraps) {φ O} [all_live.Ext] (hX : Computes φ O) {record m σ} : Shows record m σ → Outputs record m σ := by
  rintro ⟨g, s, vs, out, s', h0, h1, h2, rfl⟩
  obtain ⟨R, desk, ⟨M, D, -⟩, -, K⟩ := h φ O hX
  obtain ⟨r, hr, rec, -, hg⟩ := read_ok M h0
  have h1 := led D K hr hg h1
  obtain ⟨d, c⟩ := called D K hr hg h1
  have t := at_ok (K.responded r hr _ rec d g c vs) h2
  unfold Turn at t
  split at t; · cases t
  split at t; · cases t
  obtain ⟨ws, v | e, s₁, -, ei, ⟨⟩⟩ := t
  exact ⟨g, _, ws, out, s₁, h0, h1, ei, rfl⟩
theorem stays_of (h : Wraps) (a : Accepted) (b : Bodies) (v : Verifies) : Stays :=
  ⟨fun φ O _ hX _ _ _ s => ⟨outputs h hX s, fun r hr rec f e => a φ O hX r hr rec f _ _ _ e (outputs h hX s)⟩,
    fun X φ O hX _ _ _ s => v X φ O hX _ _ _ (@outputs h _ _ (bodies X) (b X φ O hX) _ _ _ s)⟩

theorem tagBinds_of (h : Wraps) : TagBinds := by
  intro φ O _ hX r hr x keys s record parcels hx e ek c
  obtain ⟨R, desk, ⟨M, -⟩, L, -⟩ := h φ O hX
  obtain ⟨y, ey, d, hd, _, ⟨⟩, k1, k2⟩ := (at_ok (L.deal r hr x hx keys s) e).ok
  have k := at_ok (M.deal r hr x hx keys s) ey
  split at k; · exact (not_refused k).elim
  split at k; · exact (not_refused k).elim
  dsimp only at k
  rw [show run (κ := φ) O _ = some d from hd] at k
  obtain ⟨_, ⟨⟩, k, -⟩ := k
  refine ⟨d, hd, (congrArg (bytes ·.val) k1).trans k, fun i sd n b y hy => ?_⟩
  have lp : parcels.val.length = r.N := by simpa [owned] using congrArg List.length k2
  have hp : bytes parcels.val[i.val]!.deref.val = parcelBytes (d.parcels i) ++ recordTag (d.keys i i) (i.val + 1) (gidOf φ O d.record) := by
    rw [deref_val, ← owned_getD _ (i.isLt.trans_eq lp.symm), k2, ← List.ofFn_eq_map, getD_ofFn]
  obtain ⟨-, r', hr', rec, j, eb, en, a, ha, -, t⟩ := load_ok M L hy
  rw [untagged_of hp (first_len ..)] at ha t
  refine ⟨r', hr', rec, j, eb, en, a, ha, ?_⟩
  have : a.i = j ∧ a.g.gid = gidOf φ O rec := by
    rw [Option.mem_def, run_load] at ha
    split_ifs at ha
    cases ha; exact ⟨rfl, rfl⟩
  rw [hp, this.1, this.2] at t
  refine (Classical.em _).imp (fun c : bs (a.keys j) ++ le16 (j.val + 1) ++ bs (gidOf φ O rec) =
    bs (d.keys i i) ++ le16 (i.val + 1) ++ bs (gidOf φ O d.record) => ?_)
    fun c => ⟨c, (List.append_cancel_left t).symm⟩
  obtain ⟨e, c3⟩ := List.append_inj' c (by simp)
  obtain ⟨c1, c2⟩ := List.append_inj e (by simp)
  have := (tame hr).sizes; have := (tame hr').sizes; have := i.isLt; have := j.isLt
  exact ⟨bs_inj.1 c1, Nat.succ_injective (le16_one (by omega) (by omega) c2), bs_inj.1 c3⟩

theorem late_of (h : Wraps) : Late := by
  intro φ O _ hX b g vs j n' i' k' a' hb hj hi hk hv Aside
  obtain ⟨R, desk, ⟨M, D, -⟩, L, K⟩ := h φ O hX
  obtain ⟨r, hr, rec, -, hg⟩ := read_ok M hb
  have n25 := (tame hr).sizes
  have clash {n k a} {P : all_live.Abort → Prop} (hk' : k < 256) (len : vs.length = r.N) (un : Under n k a vs) : Aside n k a P := fun ne =>
    .inr (.inr ((headNames _ _ _ _ _ _ _ _ _ (by omega) hi hk' hk (un j hj) hv).resolve_left ne))
  have turn {α β : Type} {s : link.Session} {p q : Prop} {k inner} {x : Result (Res β × link.Session)}
      {P : Res β × link.Session → α → coordinator.Session → Prop} (hk' : k < 256)
      (t : x ⦃ y => Turn s (p ∧ q ∧ vs.length = r.N) k vs inner y (P y) ⦄) :
      Aside (dig s.session) k (bytes s.list.val) fun e => x = ok (.Err e, s) := by
    obtain ⟨y, e, t⟩ := spec_imp_exists t
    unfold Turn at t
    split at t; · exact fun _ => .inl (e.trans (congrArg ok t))
    split at t; · exact fun _ => .inr (.inl (e.trans (congrArg ok t)))
    rename_i go un
    exact clash (P := fun e => x = ok (.Err e, s)) hk' (not_not.1 go).2.2 (not_not.1 un)
  refine ⟨fun ask => ?_, fun s m hl => ?_⟩
  · obtain ⟨y, e, t⟩ := spec_imp_exists (K.committed r hr g rec hg ask vs)
    obtain ⟨_, ei, en⟩ := spec_imp_exists ((L.names r hr).1 g rec hg)
    cases Result.ok_injective ei
    split at t; · exact fun _ => .inl (e.trans (congrArg ok t))
    split at t; · exact fun _ => .inr (.inl (e.trans (congrArg ok t)))
    rename_i go un
    exact clash (P := fun e => link.Session.committed g ask vs = ok (.Err e)) (by decide) (not_not.1 go) (en ▸ not_not.1 un)
  · obtain ⟨d, c⟩ := called D K hr hg (led D K hr hg hl)
    exact ⟨turn (by decide) (K.revealed r hr _ rec d g c vs), turn (by decide) (K.flagged r hr _ rec d g c vs),
      turn (by decide) (K.responded r hr _ rec d g c vs)⟩
theorem bites_of (h : Wraps) : Bites := by
  intro φ O _ hX
  obtain ⟨R, desk, ⟨M, D, -⟩, L, K⟩ := h φ O hX
  refine ⟨?_, ?_, ?_⟩
  · rintro s i b p p' ⟨⟨x, e⟩, u, ne⟩
    obtain ⟨ei, r, hr, _, _, -, -, a, -, sx, t⟩ := load_ok M L e
    obtain ⟨out, eo, res, er, k⟩ := spec_imp_exists (L.load s i b p')
    rw [u, ei] at er
    cases Result.ok_injective er
    rw [eo, k r hr a sx, u, if_neg fun c => ne (slice_of (c.trans t.symm))]
  · rintro x c q q' ctx msg ⟨⟨_, _, _, _, e⟩, ⟨ask, fresh, o, ec⟩, ⟨y, er⟩, u, l, ne⟩
    obtain ⟨-, r, hr, _, _, -, -, a, -, sx, -⟩ := load_ok M L e
    have k := at_ok (L.commit r hr x a sx ask fresh) ec
    split at k; · cases k
    obtain ⟨w, ew, _, ⟨⟩, rfl, -⟩ := k.ok
    have k := at_ok (M.commit r hr _ a sx fresh) ew
    split at k; · exact (not_refused k).elim
    obtain ⟨_, ⟨⟩, hc, -⟩ := k
    have k := at_ok (L.reveal r hr x a _ sx (.inl ⟨_, _, hc⟩) q ctx msg) er
    split at k; · cases k
    obtain ⟨z, ez, k⟩ := k.ok
    split at k; · cases k
    rename_i good
    obtain ⟨out, eo, k⟩ := spec_imp_exists (L.reveal r hr x a _ sx (.inl ⟨_, _, hc⟩) q' ctx msg)
    rw [if_neg (not_lt.2 l), u] at k
    obtain ⟨res, e', k⟩ := k
    rw [ez] at e'
    cases Result.ok_injective e'
    refine ⟨?_, z, u ▸ ez⟩
    rw [eo, (if_pos fun c => ne (slice_of ?_)).mp k]
    rw [whole c (short_length _), whole (not_not.1 good) (short_length _), u]
  · rintro g s vs vs' ⟨⟨b, m, e, hl⟩, ⟨y, s', ey⟩, u, ne⟩
    obtain ⟨r, hr, rec, -, hg⟩ := read_ok M e
    obtain ⟨d, c⟩ := called D K hr hg (led D K hr hg hl)
    have t := at_ok (K.revealed r hr _ rec d g c vs) ey
    unfold Turn at t
    split at t; · cases t
    split at t; · cases t
    rename_i go un
    have l : vs'.length = vs.length := by simpa [owned] using congrArg List.length u
    obtain ⟨out, eo, t⟩ := spec_imp_exists (K.revealed r hr _ rec d g c vs')
    rw [Turn, l, if_neg go, if_pos fun un' => ne ?_] at t
    · rw [eo, t]
    refine Slice.ext _ _ (List.ext_getElem l fun j h1 h2 => alloc.vec.Vec.ext _ _ (bytes_inj.1 ?_))
    obtain ⟨t1, e1⟩ := un' j h1
    obtain ⟨t2, e2⟩ := not_not.1 un j h2
    have := congrArg (·[j]?) u
    simp only [List.getElem?_map, owned, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at this
    rw [owned_at _ h1] at e1; rw [owned_at _ h2] at e2
    rw [← e1, ← e2, replyHead, List.drop_left' (first_len ..), List.drop_left' (first_len ..)] at this
    rw [← e1, ← e2, this]
end AllLive.Tie.Linked
