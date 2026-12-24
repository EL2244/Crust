import OutsideTables.Proof.Wire.Ends.Relay.Tests
import OutsideTables.Proof.Wire.Ends.Relay.Fake
import OutsideTables.Proof.Wire.Ends.Relay.Values

/-! # The last board reads only what the ideal steps show -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp index)
open MoulinCores (coupled_binds coupled_left coupled_maps coupled_seq)
variable {p : Profile} {R : Rings p} {g : (z : U R) → UV R z} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {s : State R} {Bd : Board R} {M : Notes R} {B : Book p} {V : Vault p}

variable (C cap key s Bd M B V) in
/-- Both sides after Commit on some attempts of a batch. -/
structure Loop (b : Name) (x : Order p) (ρ : Name → Option (Record p)) (l : State R × Board R) (r : (Desk R × Notes R) × Book p × Vault p) : Prop where
  (board : l.2 = Bd) (mid : Mid C cap s b x l.1) (desk : r.1.1 = { s.desk with book := r.2.1 }) (left : l.1.desk.book = swap r.2.1 ρ)
  right : r.2.1 = { B with committed := r.2.1.committed, tries := r.2.1.tries }
  (vault : flat r.2.2 = flat V) (notes : r.1.2 = { M with image := r.1.2.image })
  noise : ∀ n ∈ r.2.1.committed, r.2.2.noise n = modq (∑ a, l.1.noise n a).1 ∧ r.1.2.image n = image key.1.2 (∑ a, l.1.noise n a)
/-- Commit in the translator. -/
def noting (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ν : Named R) (n : Name) (s : Desk R × Notes R) : Relay R (Desk R × Notes R) :=
  (fun r : Option (Vec 6 Fq) × Desk R => (r.2, { s.2 with image := update s.2.image n (r.1.getD (s.2.image n)) })) <$>
    both C Cs cap (.commit n (ν.split C' n)) s.1
variable (G : Given g C C' Cs cap key) (t : Tied C Cs cap key s Bd M B V)
include G t
theorem loop_step {b x ρ ν i l r} (hk : B.key = some key.pub) (lt : i < x.attempts) (h : Loop C cap key s Bd M B V b x ρ l r) :
    Coupled (Loop C cap key s Bd M B V b x ρ) 1 0 (lawWith (last g C Cs cap) (committing C C' Cs cap key ν (nameOf b i) l.1) l.2)
      (lawWith (upper g C Cs cap key) (noting C C' Cs cap ν (nameOf b i) r.1) r.2) := by
  obtain ⟨u, Bd'⟩ := l
  obtain ⟨⟨W, M'⟩, B', V'⟩ := r
  obtain ⟨bd, mid, dk, lb, rb, vt, nt, ns⟩ := h
  dsimp only at bd dk mid lb rb vt nt ns ⊢
  subst bd dk
  set n := nameOf b i
  set c := ν.split C' n
  have k' : B'.key = some key.pub := by rw [rb]; exact hk
  have uv : u.vault = flat V' := by rw [mid.vault, t.vault, vt]
  rw [committing, noting, lawWith_seq, lawWith_map, under_booked]
  erw [law_both g (.commit n c) { s.desk with book := B' } V' (by simp [k'])]
  have st (ans : Answers p) (gate) (X : Book p) (hX : X.key = some key.pub) (Y) : stepBy (hashOf g) C Cs cap ans gate (.commit n c) X Y =
      if .attempt n ∈ X.made ∧ n ∉ X.committed ∧ X.tries < cap ∧ c.Sums C n then (ans (.commit n C c) Y).map fun o =>
        ((some o.1, { X with committed := insert n X.committed, tries := X.tries + 1 }), o.2) else .pure ((none, X), Y) := by
    simp only [stepBy, Book.step, hX, act]
    split_ifs
    · rw [lawWith_map, law_vault]
    · rfl
  have sl := st (half key) True u.desk.book (by rw [lb]; exact k') u.vault
  by_cases w : .attempt n ∈ B'.made ∧ n ∉ B'.committed ∧ B'.tries < cap ∧ c.Sums C n
  · rw [if_pos (by rw [lb]; exact w), show half key (.commit n C c) u.vault = .pure (0, u.vault) from rfl, PMF.pure_map] at sl
    obtain ⟨-, -, q⟩ := G.keeps.commit s u b x i c _ _ _ mid lt (goes_pure (fair_half key) (by rw [lb]; simp [swap, k']) sl)
    rw [stepped, sl, ideal', st _ _ B' k', if_pos w]
    simp only [PMF.pure_map, PMF.pure_bind, reduceCtorEq, if_false, lawWith_map, lawWith_sample, Vault.answer, PMF.map_comp, bind_pure_comp,
      PMF.monad_map_eq_map]
    have e : (u.after { u.desk.book with committed := insert n u.desk.book.committed, tries := u.desk.book.tries + 1 } u.vault).vault.items = V'.items := by
      show u.vault.items = _; rw [uv]; rfl
    rw [e]
    refine coupled_maps (noises C c n (V'.items.nonces n).x) fun y hy => ⟨rfl, (q nofun).2.2 _ y hy, rfl, ?_, ?_, vt, ?_, fun m hm => ?_⟩
    · show _ = swap _ ρ; simp only [comp_apply, State.after, lb]; rfl
    · simp only [comp_apply]; rw [rb]
    · simp only [comp_apply]; rw [nt]
    · simp only [comp_apply, State.after, Option.getD_some]
      by_cases z : m = n
      · simp only [z, update_self, and_self]
      · simp only [update_of_ne z]; exact ns m (hm.resolve_left z)
  · rw [if_neg (by rw [lb]; exact w)] at sl
    rw [stepped, sl, ideal', st _ _ B' k', if_neg w]
    simp only [PMF.pure_map, PMF.pure_bind, if_true, lawWith_pure, Option.getD_none, update_eq_self]
    exact .pure ⟨rfl, mid, rfl, lb, rb, vt, nt, ns⟩
theorem loop_run {b x ρ ν} (hk : B.key = some key.pub) (L : List ℕ) (lt : ∀ i ∈ L, i < x.attempts) {l r} (h : Loop C cap key s Bd M B V b x ρ l r) :
    Coupled (Loop C cap key s Bd M B V b x ρ) 1 0 (lawWith (last g C Cs cap) (L.foldlM (fun s i => committing C C' Cs cap key ν (nameOf b i) s) l.1) l.2)
      (lawWith (upper g C Cs cap key) (L.foldlM (fun s i => noting C C' Cs cap ν (nameOf b i) s) r.1) r.2) := by
  induction L generalizing l r with
  | nil => exact .pure h
  | cons i L ih =>
    rw [List.foldlM_cons, List.foldlM_cons, lawWith_seq, lawWith_seq]
    exact coupled_seq (loop_step G t hk (lt i (by simp)) h) fun _ _ h => ih (fun i hi => lt i (by simp [hi])) h
omit G in
theorem Tied.old {b J i} (h : Bd.jobs b = some J) (lt : i < J.order.attempts) : nameOf b i ∈ s.desk.book.committed := by
  obtain ⟨a, ha⟩ := not_forall.1 (mt (t.inv.2.jobs b).1.2 (by simp [h]))
  obtain ⟨-, -, x, e, -, c, -⟩ := t.inv.1.handed a b (not_not.1 ha)
  obtain ⟨y, e', rfl⟩ := (t.inv.2.jobs b).2 J h
  obtain rfl : x = y := Option.some.inj (e.symm.trans e')
  exact c _ ⟨by simp [batch, named], by simpa [named, jobOf] using lt⟩
theorem move_hand (a b ν) : Moves g C C' Cs cap key (.hand a b ν) s Bd M B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  obtain ⟨ε, ε', f⟩ := G.fine
  have od : s.desk.book.orders = B.orders := by rw [bk]; rfl
  simp only [Moves, Pair, outerMove, relay, od]
  rcases e : B.orders b with _ | x
  · exact .pure ⟨rfl, rfl, t⟩
  have rd : Desk.Ready C { s.desk with book := B } a b x ↔ s.desk.Ready C a b x := by simp only [Desk.Ready, bk]; rfl
  simp only [Option.elim, rd]
  split_ifs with u
  swap; · exact .pure ⟨rfl, rfl, t⟩
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 u.2.1
  replace hk : B.key = some k := by rwa [bk] at hk
  obtain rfl := t.pub k hk
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (loop_run G t (ν := s.desk.naming b ν) hk (List.range x.attempts) (fun _ => List.mem_range.1) (l := (s, Bd))
    (r := (({ s.desk with book := B }, M), B, V)) ⟨rfl, G.keeps.mid s Bd b x t.inv, rfl, bk, rfl, rfl, rfl, t.noise⟩) ?_
  rintro ⟨s', Bd'⟩ ⟨⟨W, M'⟩, B', V'⟩ ⟨bd, mid, dk, lb, rb, vt, nt, ns⟩
  dsimp only at bd dk mid lb rb vt nt ns ⊢
  subst bd dk
  obtain ⟨i₁, -, i₂⟩ := G.keeps.hand s s' Bd' a b x ν t.inv (od ▸ e) u mid
  set ν' := s.desk.naming b ν
  have rc : B'.records = B.records := by rw [rb]
  have it : V'.items = V.items := (congrArg Vault.items vt :)
  have kn : Known Cs key B' V'.items Bd'.settled Bd'.released := t.known.quiet rc (fun _ _ h => by rw [rb]; exact h)
    (fun j n o h => t.known.seeds j n o (by rwa [rb] at h)) (fun _ _ _ _ h => .inl (by rwa [rb] at h)) fun _ _ _ _ _ _ => by rw [it]
  have sv : s'.vault = flat V' := by rw [mid.vault, t.vault, vt]
  have im (b' J) (h : Bd'.jobs b' = some J) (i) (lt : i < J.order.attempts) : Bd'.image (nameOf b' i) = image key.1.2 (∑ a, s'.noise (nameOf b' i) a) := by
    rw [(mid.old _ (t.old h lt)).2]; exact t.images b' J h i lt
  have nt' : Bd'.toNotes = { M' with image := Bd'.image } := by rw [nt]; exact t.notes
  have dk : ({ s.desk with book := B', named := update s.desk.named b (some ν') } : Desk R) = { (s'.naming b ν').desk with book := B' } := by
    simp only [State.naming]; rw [mid.desk]
  have cm : s'.desk.book.committed = B'.committed := by rw [lb]; rfl
  simp only [cm]
  split_ifs with w
  swap; · exact .pure ⟨rfl, dk, i₁, ⟨ρ, lb, rc ▸ sm⟩, sv, ns, nt', im, kn⟩
  obtain ⟨al, i₃⟩ := i₂ (cm ▸ w)
  set J := jobOf key (s'.naming b ν') b x ν'
  have im' (b' J') (h : (Bd'.withJob b J).jobs b' = some J') (i) (lt : i < J'.order.attempts) :
      (Bd'.withJob b J).image (nameOf b' i) = image key.1.2 (∑ a, s'.noise (nameOf b' i) a) := by
    by_cases z : Bd'.jobs b = none
    · by_cases y : b' = b
      · subst y
        obtain rfl : J = J' := by simpa [Board.withJob, z] using h
        exact ((G.values p R C C' Cs cap ε ε' key _ _ f i₁).2 a b' x ν' (by show s'.desk.book.key ≠ none; rw [lb, rb]; simp [swap, hk]) z i lt).1
      · simp only [Board.withJob, if_pos z, update_of_ne y, Nat.unpair_pair, if_neg y] at h ⊢; exact im b' J' h i lt
    · simp only [Board.withJob, if_neg z] at h ⊢; exact im b' J' h i lt
  have jb : (Bd'.withJob b J).jobs b = some J := by
    rcases al.2.2.2.2.2 with z | z
    · simp [Board.withJob, z]
    · simp [Board.withJob, z.1]
  have nw : (Bd'.withJob b J).toNotes = { M' with image := (Bd'.withJob b J).image } := by
    unfold Board.withJob; split_ifs; exacts [by rw [nt'], nt']
  have hd : (Bd'.withJob b J).handed = Bd'.handed ∧ (Bd'.withJob b J).given = Bd'.given ∧ (Bd'.withJob b J).who = Bd'.who ∧
      (Bd'.withJob b J).settled = Bd'.settled ∧ (Bd'.withJob b J).released = Bd'.released := by
    unfold Board.withJob; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have c := G.hand p R C Cs _ _ _ _ _ _ (ownOf g) (lower g) (upper g C Cs cap key) (Bd'.withJob b J).desk
    { s.desk with book := B', named := update s.desk.named b (some ν') } M' (Bd'.withJob b J).image a b x () (B', V') (owns_lower g) (owns_upper g C Cs cap key)
    (hd.1.trans t.inv.2.handed) fun i lt => (im' b J jb i lt).trans (ns _ (w i lt)).2.symm
  rw [← nw] at c
  rw [lawWith_map, lawWith_map]
  change Coupled _ 1 0 ((lawWith (last g C Cs cap) (post (.inr (.hand a b J))) Bd').map _) _
  erw [last_post]
  unfold board; erw [if_pos al]
  simp only [lockForm, lawWith_map, PMF.map_comp]
  refine Coupled.map (c.mono (fun r r' ⟨d₁, d₂, _, d₄, d₅⟩ => ?_) le_rfl le_rfl)
  have gv : M'.given = Bd'.given := (congrArg Notes.given nt' :).symm
  have wh : M'.who = Bd'.who := (congrArg Notes.who nt' :).symm
  simp only [comp_apply, d₄, Option.map_some]
  refine ⟨by rw [d₁], ?_, G.keeps.core _ _ _ (i₃ r.1.1.sealed) ?_, ⟨ρ, lb, rc ▸ sm⟩, sv, by rw [d₅]; exact ns, ?_, by rw [d₂]; exact im', ?_⟩
  · rw [mid.desk]; rfl
  · simp only [core, gave, d₂, hd]; rw [d₅]; simp only [gv, wh, d₁, update_idem, update_self]
  · rw [d₂, d₅]; simp only [d₁, update_idem, update_self]
  · rw [hd.2.2.2.1, hd.2.2.2.2]; exact kn
theorem moves (x : Move R) : Moves g C C' Cs cap key x s Bd M B V := by
  cases x with
  | oracle z => exact move_oracle G t z
  | key named => exact move_key G t named
  | enrol a S => exact move_enrol G t a S
  | hand a b ν => exact move_hand G t a b ν
  | take j b w c mac => exact move_take G t j b w c mac
  | seeds j n e => exact move_seeds G t j n e
  | «show» j n i b κ => exact move_show G t j n i b κ
  | answer j n i e =>
    simp only [Moves, Pair, outerMove, relay, lawWith_map]
    exact Coupled.map ((send_blind G t (x := .answer j n i) trivial nofun nofun nofun trivial e).mono (fun _ _ h => ⟨congrArg Prod.snd h.1, h.2⟩) le_rfl le_rfl)
  | call x =>
    have plain (hp : Plain x) (hl : ∀ j n a b c, x ≠ .list j n a b c) : Moves g C C' Cs cap key (.call x) s Bd M B V =
        Pair g C Cs cap key (sending C Cs cap key x 0 s) Bd (relaying C Cs cap x 0 { s.desk with book := B } M) B V := by
      cases x <;> first | exact (hl _ _ _ _ _ rfl).elim | exact hp.elim | (simp only [Moves, outerMove, relay]; erw [if_pos trivial, if_pos trivial])
    cases x with
    | list j n msg pairs nm => simp only [Moves, outerMove, relay]; erw [if_pos trivial]; exact send_list G t j n msg pairs nm
    | mask j n i => rw [plain trivial nofun]; exact send_mask G t j n i 0
    | key | commit | take | seeds | answer | «show» | ask => simp only [Moves, outerMove, relay]; erw [if_neg id, if_neg id]; exact .pure ⟨rfl, rfl, t⟩
    | _ => rw [plain trivial nofun]; refine send_blind G t ?_ ?_ ?_ ?_ ?_ 0 <;> first | trivial | nofun

omit G t in
theorem stepRelay (keeps : PartKeeps) : StepRelay := fun p R C C' Cs cap ε ε' α E P' g fine => by
  have G (key) : Given g C C' Cs cap key := ⟨⟨ε, ε', fine⟩, keeps p R C C' Cs cap ε ε' key _ fine, fakePair, handPair, readPair, values⟩
  refine whole_le g (Rel C Cs cap) (fun key => ⟨rfl, (G key).keeps.first, ⟨_, rfl, fun _ => Iff.rfl⟩, rfl, nofun, rfl, nofun, .first⟩) ?_ ?_
  · rintro key x ⟨s, Bd⟩ ⟨⟨W, M⟩, B, V⟩ ⟨e, t⟩
    dsimp only at e t
    subst e
    rw [fixed_boardMove, fixed_stepsMove]
    exact Coupled.map (moves (G key) t x)
  · rintro key ⟨s, Bd⟩ ⟨⟨W, M⟩, B, V⟩ ⟨-, t⟩
    obtain ⟨ρ, e, -⟩ := t.book
    dsimp only at e ⊢
    rw [e, t.vault]; exact ⟨rfl, rfl, rfl, rfl⟩

end OutsideTables.Wire.Ends
