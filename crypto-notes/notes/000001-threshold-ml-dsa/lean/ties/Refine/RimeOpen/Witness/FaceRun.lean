import Refine.RimeOpen.Witness.Face
import Refine.RimeOpen.Proof.Face.RunTop
/-! # Runs to a signature meet the relation on runs -/
noncomputable section
namespace Rime.Tie.OpenTie.Witness
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open Finset
open Common hiding fixed
open Rime.Tie.Witness (outside outside_computes some_slice)
open Rime.Tie.Witness.Whole (Made slice_of)
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt floorOn

section
variable {ℓ : Line} [rime.Ext] (x : OpenSigner) (y : group.Group) (i : Fin ℓ.n)
/-- A run reaches k with the seat s, and v holds the bytes b at the place of party i and meets the premise on its link. -/
def Meets (k : OpenCoordinator) (s : Seat) (v : Slice Text) (b : Bytes) : Prop := Attends x y i k s ∧ At i k v.val b ∧ Brought y i k s v
/-- The call signed gives a signature, the next offer asks nobody, and the run goes on to a batch on the handles that wait. -/
def Goes (k : OpenCoordinator) (v : Slice Text) : Prop :=
  ∃ sig k' names w k₁ salts q k'', k.signed y v = ok (.Ok (some sig), k') ∧ k'.offer y names = ok (.Ok w, k₁) ∧ (∀ b ∈ w.val, b = silence) ∧
    k₁.begin y w.deref salts = ok (.Ok q, k'') ∧ Attends x y i k'' .mute
/-- Three rounds. The seats offer, commit, reveal and sign each stand with their reply at a call that passes. As a control, other bytes that answer at Sign convict
party i. -/
def Thrice : Prop := (∃ k m v salts out k', Meets x y i k (.offer m) v (bytes m.val) ∧ k.begin y v salts = ok (.Ok out, k')) ∧
  (∃ k c m v k', Meets x y i k (.commit c m) v (bytes m.val) ∧ k.committed y v = ok (.Ok (), k')) ∧
  (∃ k w m v out k', Meets x y i k (.reveal w m) v (bytes m.val) ∧ k.revealed y v = ok (.Ok out, k')) ∧
  ∃ k m v, Meets x y i k (.sign m) v (bytes m.val) ∧ Goes x y i k v ∧
    ∃ (v' : Slice Text) (l : U16), ∃ k', l.val = i.val + 1 ∧ k.signed y v' = ok (.Err (.Party l), k') ∧ ¬ Brought y i k (.sign m) v'
/-- One run of two signers. The value of party i is taken early and it signs last. The peer j answers Reveal and Sign at once, and its Sign value is held. -/
def Twain (x' : OpenSigner) (j : Fin ℓ.n) : Prop := i ≠ j ∧ ∃ k w m v out k' q m' v',
  Meets x y i k (.early w) v [] ∧ Meets x' y j k (.both m) v (bytes m.val) ∧ k.revealed y v = ok (.Ok out, k') ∧
  At i k out.val (bytes (q : Slice U8).val) ∧ x.sign w q = ok (.Ok m') ∧
  Meets x y i k' (.sign m') v' (bytes m'.val) ∧ Meets x' y j k' .mute v' [] ∧ Goes x y i k' v'
end
/-- At functions, a description and recovery data that meet the premises of Attended, each party has such runs. -/
def Attending (ℓ : Line) : Prop := ∃ (X : rime.Ext) (φ : Fns) (κ : Caps (rowOf ℓ).n) (O : Oracles φ κ) (p : Description (G φ κ)) (d b : Slice U8),
  Computes φ O ∧ (∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) ∧ Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧
  ∃ r y, ∃ (s : Fin ℓ.n → _) (x : Fin ℓ.n → OpenSigner), IsRecord p (bytes b.val) r ∧ group.group d b = ok (.Ok y) ∧
    (∀ j, OpenSigner.recover (s j) d b = ok (.Ok (x j)) ∧ (∃ l, (x j).party = ok l ∧ l.val = j.val + 1) ∧ Thrice (x j) y j) ∧
    (ℓ.t = 2 → ∃ i j, Twain (x i) y i (x j) j)

section
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [rime.Ext] {J F y} (hℓ : ℓ ∈ lines) (Ju : Judges O g J y)
  (D : DeskFace O g J F y) {S : SignerSet (G φ κ)} {x : Fin ℓ.n → OpenSigner} {k : OpenCoordinator} {u : Table ℓ} (h : F k u)
include D h
theorem at_mem (hS : u.signers = S.1) {v : List Text} {M : Fin ℓ.t → Text} (hv : v = .ofFn M) (j) : At (mem S j) k v (bytes (M j).deref.val) := by
  rw [deref_val, hv, ← slot_mem hS]; exact Face.slot_at' D h _
theorem brings (hS : u.signers = S.1) {v : Slice Text} {M : Fin ℓ.t → Text} (hv : v.val = .ofFn M) {j s} (e : s.reply = some (M j) ∨ M j = silence) :
    Brought y (mem S j) k s v := fun b hb l c _ ec a => by
  rw [Face.at_slot D h hb, hv, slot_mem hS] at ec ⊢
  rcases e with e | e
  · exact ⟨_, e, rfl⟩
  obtain ⟨_, -, -, _, -, _, _, -, n, -⟩ := (at_ok ((D.shows k u h).2.2.2.2.2 l c) a).1 rfl
  rw [ec, e] at n; cases n
theorem meets (hS : u.signers = S.1) {v : Slice Text} {M : Fin ℓ.t → Text} (hv : v.val = .ofFn M) {j s} (a : Attends (x (mem S j)) y (mem S j) k s)
    (e : s.reply = some (M j) ∨ M j = silence) : Meets (x (mem S j)) y (mem S j) k s v (bytes (M j).val) :=
  ⟨a, by simpa only [deref_val] using at_mem D h hS hv j, brings D h hS hv e⟩
theorem goes {order M i s} (a : Attends (x i) y i k s) (d : Done y order k M) : ∃ v : Slice Text, v.val = .ofFn (n := ℓ.t) M ∧ Goes (x i) y i k v := by
  obtain ⟨v, sig, k', hv, e, -, names, w, k'', e', hw, salts, q, k₃, e'', -⟩ := d
  obtain ⟨u', h', -⟩ := Face.signed_moved D h e
  obtain ⟨u'', h'', -⟩ := Face.offer_moved D h' e'
  refine ⟨v, hv, sig, k', names, w, k'', salts, q, k₃, e, e', fun b hb => ?_, e'',
    ((a.signed e).offer e' (Face.slot_at' D h' _) .mute).begin (fun b hb => ?_) e'' (Face.slot_at' D h'' _) .mute⟩
  · rw [hw] at hb
    obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hb; rfl
  rw [deref_val, hw] at hb
  obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hb
  have := usize_big
  show 0 + _ ≤ _; omega
omit h
variable {a : Fin ℓ.n → Held (G φ κ)} {R : Links φ κ} (Sg : ∀ j, Signs O R (x j).x g (a j)) {order : Slice U16} {no}
  (hS : ∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val = l.map (·.val + 1) → (l.take ℓ.t).toFinset = S.1)
include Sg hS in
/-- Up to the Reveal requests, with the seats before them. -/
theorem seats_opened {P : (Fin ℓ.t → open.OpenCommitted) → OpenCoordinator → (Fin ℓ.t → Text) → U16 → Slice U8 → Slice U8 → Prop}
    (h : FaceOpens y order (x ∘ mem S) no fun c k r n ctx msg => msg.length = 0 ∧ P c k r n ctx msg) :
    (∀ j, (∃ k m v salts out k', Meets (x (mem S j)) y (mem S j) k (.offer m) v (bytes m.val) ∧ k.begin y v salts = ok (.Ok out, k')) ∧
      ∃ k c m v k', Meets (x (mem S j)) y (mem S j) k (.commit c m) v (bytes m.val) ∧ k.committed y v = ok (.Ok (), k')) ∧
    ∃ c k r n ctx msg u, P c k r n ctx msg ∧ F k u ∧ u.signers = S.1 ∧
      ∀ j s, Hears (x (mem S j)) (.idle (c j)) .Reveal (bytes (r j).deref.val) s → Attends (x (mem S j)) y (mem S j) k s := by
  have big := usize_big
  obtain ⟨f, n, names, salts, ctx, msg, aud, o, o', c, q₀, m, q, e, r, k₀, w₀, k₁, k₂, v, k₃, w, k₄, e₀, -, e₁, h₀, eo, -, ⟨v₁, w₁, hv₁, e₂, h₁⟩, -, ec, -,
    hv, e₃, e₄, hw, -, nil, p⟩ := h
  obtain ⟨p1, p2⟩ := at_ok (D.new order) e₀
  obtain ⟨l, hl, el⟩ : ∃ l : List (Fin ℓ.n), l.Perm (List.finRange _) ∧ nats order.val = l.map (·.val + 1) := by
    by_contra n; push_neg at n; exact not_refuses (p1 n)
  have f₀ := gives_ok (p2 l hl el)
  have s₀ : Table.signers ⟨l, fun _ => [], ∅, ∅, none, none, (0#u64, 0#u64)⟩ = S.1 := hS l hl el
  have room : Roomy v₁ := fun b hb => by
    rw [hv₁] at hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    obtain ⟨z, ez, c, -, ec⟩ := Face.offer_ran (eo j)
    have := (offered (Sg _) (.first ez)).1
    rw [Rust.bytes_length] at this
    rw [Room, ec, List.length_append, c.property, this]; simp; omega
  have rm : Room (msg.length + 2 ^ 22) := by rw [Room, nil]; omega
  obtain ⟨u₁, f₁, s₁⟩ := Face.offer_moved D f₀ e₁
  obtain ⟨u₂, f₂, s₂⟩ := Face.begin_moved D f₁ room e₂
  obtain ⟨u₃, f₃, s₃⟩ := Face.committed_moved D f₂ e₃
  obtain ⟨u₄, f₄, s₄⟩ := Face.reveal_moved D f₃ rm e₄
  replace s₁ := s₁.trans s₀; replace s₂ := s₂.trans s₁; replace s₃ := s₃.trans s₂; replace s₄ := s₄.trans s₃
  have a₁ (j) : Attends (x (mem S j)) y (mem S j) k₁ (.offer (m j)) :=
    (Attends.start (.new e₀) (D.shows _ _ f₀).2.2.1).offer e₁ (at_mem D f₀ s₀ h₀ j) (.offer (eo j))
  have a₂ (j) : Attends (x (mem S j)) y (mem S j) k₂ (.commit (c j) (e j)) :=
    (a₁ j).begin room e₂ (at_mem D f₁ s₁ h₁ j) (.commit (.first (eo j)) (ec j))
  exact ⟨fun j => ⟨⟨_, _, _, _, _, _, meets D f₁ s₁ hv₁ (a₁ j) (.inl rfl), e₂⟩, _, _, _, _, _, meets D f₂ s₂ hv (a₂ j) (.inl rfl), e₃⟩,
    c, k₄, r, n, ctx, msg, u₄, p, f₄, s₄, fun j s hs => ((a₂ j).committed (brings D f₂ s₂ hv (.inl rfl)) e₃).reveal rm e₄ (at_mem D f₃ s₃ hw j) hs⟩
include Sg hS in
theorem thrice {lie} (safe : ∀ j k s, Attends (x j) y j k s → Shielded y j k s)
    (h : FaceOpens y order (x ∘ mem S) (fun j => (mem S j).val + 1) fun c k r n ctx msg => msg.length = 0 ∧
      FaceUsual y order (x ∘ mem S) (fun j => (mem S j).val + 1) c k r n ctx msg lie) (j) : Thrice (x (mem S j)) y (mem S j) := by
  obtain ⟨a, c, k, r, n, ctx, msg, u, ⟨z, e, g, m, k', e₁, -, ⟨v, w, hv, e₂, hw⟩, e₃, -, d, bad⟩, f, s, hear⟩ := seats_opened D Sg hS h
  obtain ⟨p, e₄, e₅⟩ := e₁ j
  have a₁ := hear j _ (.reveal e₄ e₅)
  obtain ⟨u', f', s'⟩ := Face.revealed_moved D f e₂
  have a₂ := a₁.revealed (brings D f s hv (.inl rfl)) e₂ (at_mem D f s hw j) (.sign (e₃ j))
  obtain ⟨v', hv', go⟩ := goes D f' a₂ d
  obtain ⟨-, b, v₂, l, k₂, -, -, hl, e₆, -⟩ := bad j
  exact ⟨(a j).1, (a j).2, ⟨_, _, _, _, _, _, meets D f s hv a₁ (.inl rfl), e₂⟩, _, _, _, meets D f' (s'.trans s) hv' a₂ (.inl rfl), go, v₂, l, k₂, hl, e₆,
    fun c => at_ok (P := fun r => _) ((safe _ _ _ a₂).values v₂ c).2.2 e₆ ⟨_, rfl, congrArg Why.party hl⟩⟩
include Ju Sg hS in
theorem twain (h : FaceOpens y order (x ∘ mem S) (fun j => (mem S j).val + 1) fun c k r n ctx msg => msg.length = 0 ∧
      FacePaired y order (x ∘ mem S) (fun j => (mem S j).val + 1) c k r n ctx msg) : ∃ i j, Twain (x i) y i (x j) j := by
  obtain ⟨-, c, k, r, n, ctx, msg, u, ⟨i, j, own, p, z, e, b, k₁, q, reply, g, k₂, m, ne, ho, e₁, e₂, e₃, e₄, e₅, ⟨v, w, hv, e₆, hw⟩, -, e₇, d⟩, f, s, hear⟩ :=
    seats_opened D Sg hS h
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, f₁⟩ := Face.pair_parts Ju D f e₃
  obtain ⟨u₂, f₂, s₂⟩ := Face.revealed_moved D f₁ e₆
  have a₁ : Attends (x (mem S i)) y (mem S i) k₁ (.early z) := (hear i _ (.reveal e₁ e₂)).beside ho (fun _ _ _ _ _ => ⟨e, rfl, by rw [deref_val]⟩) e₃
  have b₁ : Attends (x (mem S j)) y (mem S j) k₁ (.both reply) := (hear j _ .waits).pair (fun c => ne (mem_inj S (Fin.ext (by dsimp only at ho; omega)))) e₃
    (by simpa only [deref_val] using Hears.pair (x := x (mem S j)) e₄ e₅)
  have m₁ := meets D f₁ s hv a₁ (.inr (Function.update_of_ne ne ..))
  have m₂ := meets D f₁ s hv b₁ (.inl (by rw [Function.update_self]; rfl))
  have a₂ := a₁.revealed m₁.2.2 e₆ (at_mem D f₁ s hw i) (.last e₇)
  have b₂ := b₁.revealed m₂.2.2 e₆ (at_mem D f₁ s hw j) .mute
  obtain ⟨v₁, hv₁, g₁⟩ := goes D f₂ a₂ d
  have m₃ := meets D f₂ (s₂.trans s) hv₁ a₂ (.inl (by rw [Function.update_self]; rfl))
  have m₄ := meets D f₂ (s₂.trans s) hv₁ b₂ (.inr (Function.update_of_ne ne.symm ..))
  rw [Function.update_of_ne ne] at m₁
  rw [Function.update_self] at m₂ m₃
  rw [Function.update_of_ne ne.symm] at m₄
  exact ⟨_, _, fun c => ne (mem_inj S c), _, _, _, _, _, _, _, _, _, m₁, m₂, e₆, at_mem D f₁ s hw i, e₇, m₃, m₄, g₁⟩
end
theorem attending_at (H : Refines) (HF : Faces) (HA : Attended) {ℓ a b r x h w v} (toy : Toy ℓ a b r x h w v) : Attending ℓ := by
  let X := outside (fns ℓ) (oracles toy)
  have hX : Computes (fns ℓ) (oracles toy) := outside_computes ..
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (wire (fns ℓ) (caps toy)) (description toy)) (by
    have := toy.small
    simp [paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description]; omega)
  obtain ⟨-, -, -, R, L, K, Y, Sg, Co⟩ := (H _ ℓ toy.mem _ _ hX).2 _ d (names toy) hd
  obtain ⟨SF, DF⟩ := HF _ ℓ toy.mem _ _ hX _ d R K
  obtain ⟨fresh, data, mk, hdata⟩ := made toy K Y
  have rec' : IsRecord (description toy) (bytes data.deref.val) (record toy fresh) := by rw [deref_val, hdata]; exact isRecord toy fresh
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (K.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := Tie.Witness.gives (hy _ rec') (checks toy fresh)
  obtain ⟨J, Ju⟩ := Co y _ hy'
  obtain ⟨F, D, -⟩ := DF y _ J hy' Ju
  have (j : Fin ℓ.n) : ∃ x s, OpenSigner.recover (arr 32#usize (seedOf j)) d data.deref = ok (.Ok x) ∧ s.i = j ∧
      (∀ S, shareOf s.E s.i S = 0) ∧ R.signer x.x (group toy fresh) s := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf j)) data.deref)
    have k : key (arr 32#usize (seedOf j)) = seedOf j := fixed_arr 32#usize _
    obtain ⟨s, hs, hi, hz⟩ := recovers toy fresh j
    have h := (h _ rec').2 j (by rw [k]; exact lists toy j)
    rw [k] at h
    obtain ⟨x, rfl, hx, -⟩ := Tie.Witness.gives h (by rw [hs]; rfl)
    obtain ⟨f, ef, rfl⟩ := spec_imp_exists (at_ok (K.sizes _ _ (at_ok (K.holds _ _ _ hx).1 rfl)) rfl).2.2.2.1
    obtain ⟨r', e', h'⟩ := spec_imp_exists (Host.expects.2.2.2.2.1 _ _ _ _ e)
    exact ⟨⟨x⟩, s, e'.trans (by rw [h']; exact congrArg ok (if_pos ef)), hi, hz, hx⟩
  choose x s ex hi hs hx using this
  have gy := (spec_ok _).1 (K.shows y _ hy').2.1
  have no (j) : ∃ l, (x j).party = ok l ∧ l.val = j.val + 1 := ⟨_, rfl, (at_ok (K.holds _ _ _ (hx j)).2 rfl).trans (by rw [hi]; rfl)⟩
  have safe (j k w) (a : Attends (x j) y j k w) : Shielded y j k w :=
    HA _ ℓ toy.mem _ _ hX (fun _ _ _ _ _ _ => rfl) _ d (names toy) hd _ _ _ _ _ _ y j _ rec' rec' rfl rfl (ex j) (.inl ey) (no j).choose_spec.1
      (no j).choose_spec.2 k w a
  have Sg' (j) := Sg _ _ _ (hx j)
  have SF' (j) := SF L _ _ _ (hx j) (Sg' j)
  have small := toy.small.2
  have sizes := line_bounds_keys ℓ toy.mem
  have runs (l : List (Fin ℓ.n)) (hl : l.Perm (List.finRange _)) : ∃ S : SignerSet (G (fns ℓ) (caps toy)), S.1 = (l.take ℓ.t).toFinset ∧
      (∀ j, Thrice (x (mem S j)) y (mem S j)) ∧ (ℓ.t = 2 → ∃ i j, Twain (x i) y i (x j) j) := by
    have ll : l.length = ℓ.n := hl.length_eq.trans List.length_finRange
    let S : SignerSet (G (fns ℓ) (caps toy)) := ⟨(l.take ℓ.t).toFinset, by
      rw [List.toFinset_card_of_nodup ((hl.nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist ..)), List.length_take, ll]
      exact min_eq_left sizes.2.1⟩
    let order : Slice U16 := .from (l.map fun j => ⟨.ofNatLT (j.val + 1) (by have := j.isLt; show _ < 2 ^ 16; omega)⟩) (by simp; scalar_tac)
    have ho : nats order.val = l.map (·.val + 1) := by rw [Slice.from_val, nats, List.map_map]; rfl
    have one (l' : List (Fin ℓ.n)) (_ : l'.Perm (List.finRange _)) (e : nats order.val = l'.map (·.val + 1)) : (l'.take ℓ.t).toFinset = S.1 := by
      rw [List.map_injective_iff.2 (fun a b c => Fin.ext (Nat.succ_injective c)) (e.symm.trans ho)]
    have nil {m : Slice U8} (h : bytes m.val = []) : m.length = 0 := by simpa using congrArg List.length h
    exact ⟨S, rfl, thrice D Sg' one safe (face_opens toy Ju D Sg' SF' hi hl rfl ho fun _ _ _ _ _ _ _ _ _ hk ht hn nl hq ry =>
        ⟨nil nl, face_usual toy Ju D Sg' SF' hi hs gy hk ht hn nl hq ry⟩),
      fun two => twain Ju D Sg' one (face_opens toy Ju D Sg' SF' hi hl rfl ho fun _ _ _ _ _ _ _ _ _ hk ht hn nl hq ry =>
        ⟨nil nl, face_paired toy Ju D Sg' SF' hi hs gy hk ht hn nl hq ry two⟩)⟩
  refine ⟨X, _, _, _, _, d, data.deref, hX, fun _ _ _ _ _ _ => rfl, names toy, hd, _, y, _, x, rec', ey, fun j => ⟨ex j, no j, ?_⟩,
    (runs _ (.refl _)).choose_spec.2.2⟩
  obtain ⟨S, eS, a, -⟩ := runs (j :: (List.finRange _).erase j) (List.perm_cons_erase (List.mem_finRange j)).symm
  refine onto S (P := fun j => Thrice (x j) y j) a j ?_
  obtain ⟨t, ht⟩ : ∃ t, ℓ.t = t + 1 := ⟨ℓ.t - 1, by have := (Face.line_sizes toy.mem).1; omega⟩
  rw [eS, ht]; simp
theorem attending (H : Refines) (HF : Faces) (HA : Attended) : ∀ ℓ ∈ lines, Attending ℓ := fun _ h => attending_at H HF HA (toy h)
end Rime.Tie.OpenTie.Witness
