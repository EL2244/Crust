import Sylvanite.Spec.Tokens.Visits
import Sylvanite.Proof.Defs.Tokens.IndGame
import Sylvanite.Proof.Impl.Tokens.UnlinkTie
import Sylvanite.Proof.Impl.Tokens.MachineCalls
import Sylvanite.Proof.Impl.Tokens.Accept
import Sylvanite.Proof.Impl.Tokens.DirKeys
/-! What holds of a refilling object, of `rust`, of lists and of wallets without secrets. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Visits
open Client Impl Impl.Tok Impl.Tok.Cl Tok.Ind

abbrev Act := Action Unit Unit Stock

/-! ### Refilling -/

noncomputable def batch (c : Config L) : ℕ := c.kind.outputs * c.count
noncomputable def blank (c : Config L) (p : Plan) (e : Entry) : Blank := ⟨⟨c.kind.value, (), p.digest, sha256 e.key⟩, (), p.ext, p.till⟩
variable (c : Config L) (Hd : Head → Prop) (P : Entry → Prop) (t : ℕ)

variable {c Hd P t} {p : Pos} {a : Act} {m : Memory}

theorem parts_length {l r} (h : allParts l = .ok r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons x xs ih =>
    rcases x with _ | x
    · cases h
    · simp only [allParts] at h
      cases e : allParts xs <;> rw [e] at h <;> cases h
      simp [ih e]

theorem answers_length {ks x y z} (p : getResponses ks x = some (y, z)) : y.length = ks.length := by
  induction ks generalizing x y with
  | nil => cases p; rfl
  | cons k ks ih =>
    obtain ⟨u, -, q⟩ := Option.bind_eq_some_iff.1 p
    obtain ⟨⟨v, w⟩, q', e⟩ := Option.map_eq_some_iff.1 q
    cases e; exact congrArg (· + 1) (ih q')

theorem split_len {b k n l} (h : L.split b k n = .ok l) : l.length = n := by
  change orElse _ (readResponses (List.replicate n k) b) = _ at h
  cases q : readResponses (List.replicate n k) b <;> rw [q] at h <;> cases h
  obtain ⟨x, -, q⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨⟨y, z⟩, p, q'⟩ := Option.bind_eq_some_iff.1 q
  have : y = l := by dsimp only at q'; split at q' <;> cases q'; rfl
  exact this ▸ (answers_length p).trans List.length_replicate

theorem count_pos (hc : ConfigOk c) : 1 ≤ c.count := by have := hc.batch; unfold Config.count; split <;> omega

theorem responses_len (hc : ConfigOk c) {e : Ev} {parts} (h : responses c e = .ok parts) : parts.length = c.count := by
  have := count_pos hc
  cases e <;> simp only [responses, reduceCtorEq] at h
  split_ifs at h
  · change (L.split ‹_› c.kind c.count).bind _ = _ at h
    cases q : L.split ‹_› c.kind c.count <;> rw [q] at h
    · cases h
    · exact (parts_length h).trans (split_len q)
  · cases h; simp; omega

theorem signed_eq {q e} {ns ys : List Unit} (h : ns.length = batch c) (h' : ys.length = batch c) :
    signed c q e ns ys = .replicate (batch c) (blank c q e) := by
  refine List.eq_replicate_iff.2 ⟨by simp [signed, h, h'], fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.getElem_of_mem hx
  simp only [signed, List.getElem_zipWith]; rfl

theorem step_add {q got} {s : Stock} (h : s.version < top) :
    step c m (.addRead q got) (.wallet s (some s)) =
      (m, .addSwap q got, .swapW s ⟨s.version + 1, add (others c.kind.value q s.held) got⟩) := by
  simp [step, orRefund, Event.toWallet, h]

/-! ### Rust actions -/

theorem rust_of {x r} (h : Pub.seeB (x.map (fun _ => []) (fun _ => []) fun _ => []) = actionV r) : rust x = r := by
  rw [rust, h, Function.partialInv_left Un.actionV_inj]; rfl
theorem rust_read : rust .readW = .Read 2#u8 := rust_of rfl
theorem rust_swap (o n) : rust (.swapW o n) = .Swap 2#u8 (.new _) (.new _) := rust_of rfl
theorem rust_list : rust .list = .List := rust_of rfl
theorem rust_header (x) : rust (.header x) = .Header (.new _) := rust_of rfl
theorem rust_fail (e) : rust (.fail (errV e)) = .Fail e := rust_of rfl
theorem rust_store : rust (.fail .store) = .Fail .Store := rust_fail .Store
theorem rust_empty : rust (.fail .empty) = .Fail .Empty := rust_fail .Empty
theorem rust_network : rust (.fail .network) = .Fail .Network := rust_fail .Network
theorem rust_zero : rust (.count 0) = .Count 0#usize := rust_of rfl
theorem rust_err {e} (h : ∀ n, e ≠ .oprf n) : ∃ x, errV x = e ∧ rust (.fail e) = .Fail x := by
  have : ∃ x, errV x = e := by
    cases e <;> first | exact (h _ rfl).elim | skip
    exacts [⟨.Malformed, rfl⟩, ⟨.Unsupported, rfl⟩, ⟨.Directory, rfl⟩, ⟨.NoKey, rfl⟩, ⟨.Extensions, rfl⟩, ⟨.Challenge, rfl⟩,
      ⟨.Forged, rfl⟩, ⟨.Spent, rfl⟩, ⟨.Store, rfl⟩, ⟨.Budget, rfl⟩, ⟨.Empty, rfl⟩, ⟨.Refused, rfl⟩, ⟨.Network, rfl⟩]
  obtain ⟨x, rfl⟩ := this
  exact ⟨x, rfl, rust_fail x⟩

theorem rust_inv {x r} (h : rust x = r) :
    r = .List ∨ Pub.seeB (x.map (fun _ => []) (fun _ => []) fun _ => []) = actionV r := by
  unfold rust at h
  cases e : Function.partialInv actionV (Pub.seeB (x.map (fun _ => []) (fun _ => []) fun _ => [])) <;> rw [e] at h
  · exact .inl h.symm
  · exact .inr (h ▸ ((Function.partialInv_of_injective Un.actionV_inj _ _).1 e).symm)

theorem choose_err {os o e} (h : choose c os o = .error e) : e = .challenge ∨ e = .unsupported := by
  unfold choose at h
  split at h
  · cases h; simp
  have : ∀ z, (z = .challenge ∨ z = .unsupported) → first c o os z = .error e → e = .challenge ∨ e = .unsupported := by
    clear h
    induction os with
    | nil => rintro z a ⟨⟩; exact a
    | cons x xs ih =>
      intro z a b
      unfold first at b
      split at b
      · cases b
      rename_i e' q
      refine ih _ ?_ b
      split
      · exact a
      unfold fits at q
      dsimp only at q
      split_ifs at q <;> cases q <;> simp
  exact this _ (by simp) h

theorem choose_lt {os o i} (h : choose c os o = .ok i) : i < c.cells.length := by
  unfold choose at h
  split at h
  · cases h
  generalize Err.unsupported = z at h
  induction os generalizing z with
  | nil => cases h
  | cons x xs ih =>
    unfold first at h
    split at h
    · rename_i q
      cases h
      unfold fits at q
      dsimp only at q
      split_ifs at q <;> cases q; assumption
    · exact ih _ h

/-! ### Lists and settings -/

theorem kind_lt {k : Kind} (h : k ∈ kinds) : k.value < 65536 := by revert k; decide

theorem picked {k : Kind} (hk : k ∈ kinds) {s : Slice U8} {d w d' x} {n : U64} (h : json.read_directory s = .ok (.Ok d))
    (l : (readDirectory (bytesV s.val)).elim (.error .malformed) (fun d => orElse .directory (Dir.shipped d w)) = (.ok d' : Except Err _)) (e : L.current d' k.value n.val = some x) :
    ∃ y, Keys.picks d (.ofNatCore (k.value % 65536) (Nat.mod_lt _ (by decide))) n = .ok (some y) ∧ y ∈ d.keys.val ∧
      y.kind.val = k.value ∧ entryV y = x := by
  have r := c_read_directory s
  rw [h, WP.spec_ok] at r
  rw [← r] at l
  obtain rfl : d' = ⟨dirV d, 0⟩ := by
    simp only [Option.elim, orElse] at l
    cases z : Dir.shipped (dirV d) w <;> rw [z] at l <;> cases l
    exact (Dir.shipped_some z).1
  obtain ⟨o, p, v⟩ := WP.spec_imp_exists (c_current ⟨d⟩ (.ofNatCore (k.value % 65536) (Nat.mod_lt _ (by decide))) n)
  have : (U16.ofNatCore (k.value % 65536) (Nat.mod_lt _ (by decide))).val = k.value := by
    rw [U16.ofNatCore_val_eq, Nat.mod_eq_of_lt (kind_lt hk)]
  rw [this] at v
  obtain ⟨y, rfl, q⟩ := Option.map_eq_some_iff.1 (v.trans e)
  obtain ⟨a, b, -⟩ := Dir.current_newest e
  obtain ⟨z, m, u⟩ := List.mem_map.1 b
  refine ⟨y, p, ?_, by rw [← a, ← q]; rfl, q⟩
  rwa [← entryV_inj (u.trans q.symm)]

theorem admitted_cfg {code k} {c : accept.Config} (h : (Engine.admitted code k c).isSome) :
    ConfigOk (cfgV (Engine.completed c)) ∧ (cfgV (Engine.completed c)).kind = k ∧
      (Engine.completed c).window = c.window := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
  split at e <;> cases e
  rename_i q
  have : Engine.completed c = { c with kind := x } := by simp [Engine.completed, hx]
  obtain ⟨r, er, hr⟩ := Un.val_of_spec (config_ok_spec { c with kind := x })
  rw [this]
  exact ⟨hr (Option.some.inj (er.symm.trans q.2.1)), q.2.2, rfl⟩

theorem batch_bound (hc : ConfigOk c) : 1 ≤ batch c ∧ batch c ≤ 31 := by
  have k : ∀ k ∈ kinds, k.outputs = 1 ∨ k.outputs = 31 := by decide
  have := hc.batch
  unfold batch Config.count
  rcases k _ hc.kind with e | e <;> simp [e] <;> omega

/-! ### Wallets -/

open _root_.Classical

def headOf (x : Blank) : Head := (pileOf x).1

theorem length_le_heads {l : List Blank} {H : List Head} {B} (h : ∀ x ∈ l, headOf x ∈ H)
    (b : ∀ y ∈ H, (l.filter (headOf · = y)).length ≤ B) : l.length ≤ H.length * B := by
  induction H generalizing l with
  | nil => cases l with
    | nil => simp
    | cons x _ => cases h x (.head _)
  | cons y H ih =>
    have := ih (l := l.filter fun x => !decide (headOf x = y)) (fun x hx => by
      have := List.mem_filter.1 hx
      exact (List.mem_cons.1 (h x this.1)).resolve_left (by simpa using this.2))
      fun z hz => (List.filter_sublist.filter _).length_le.trans (b z (.tail _ hz))
    rw [List.length_eq_length_filter_add (fun x => decide (headOf x = y)), List.length_cons, Nat.succ_mul]
    have := b y (.head _)
    omega

theorem fit_iff {q : Plan} {x : Blank} : q.Fit x ↔ headOf x = (q.digest, q.ext) := by simp [Plan.Fit, headOf, pileOf]

theorem pick_sub (k) (q : Plan) (l : List Blank) : (pick k q l).2.Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold pick; split_ifs
    exacts [List.filter_sublist.cons _, ih.cons_cons _, ih.cons _]

end Sylvanite.Tok.Visits
