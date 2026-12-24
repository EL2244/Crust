import MoulinHelped.Witness.SigningOnBytes.Keyed
import MoulinHelped.Witness.SigningOnBytes.MachTop
import MoulinHelped.Witness.SigningOnBytes.Rounds
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Run.Ideal (code table seats seats_length begun Fresh' at_seat code_key_rid code_batch_rid code_roster code_key code_image code_holds mark_zero)
open MoulinHelped.ByteMove.Run.OnBytes (wideAt)
open MoulinHelped.Witness (tb)
open MoulinHelped.Witness.More (fineTable)

theorem set_g {S : Sc} {g} (e : S.g = g) : S = { S with g := g } := by subst e; rfl
theorem enter_make {G : Setup} {e : Entry G} {ρ} (t : e.transcript.task = .keygen ρ) (v s) : State.enter (wideAt v) e s = State.settle (wideAt v) s.runs.length
    ((fun _ => none) <$> keygenFinish (.keygen ρ) e.party (e.transcript.reply 1).sid e.runNo e.keyNo)
    { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, e.out + Pi.single .wideMask v), [], none, none⟩] } := by
  obtain ⟨j, ⟨t', past⟩, no, of, told, out⟩ := e; subst t; rfl
theorem enter_batch {G : Setup} {e : Entry G} {S key K} (t : e.transcript.task = .batch S key K) (v s) : State.enter (wideAt v) e s =
    State.settle (wideAt v) s.runs.length (some <$> openMaskedKey (.batch S key K) e.party key (e.transcript.reply 4).word e.revealed)
    { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, update e.out .key (cut (2944, 1280) ((s.share (.batch S key K) e.party).getD 0))), [], none, none⟩] } := by
  obtain ⟨j, ⟨t', past⟩, no, of, told, out⟩ := e; subst t; rfl
theorem share_of {s : State Tri} {key : KeyInfo} {v : Sit → Vals} (a : ∀ y ∈ s.stored, y.2.1 = key ∧ y.2.2 = v y.1) {j} (m : (j, key, v j) ∈ s.stored) :
    s.share (tb key) j = some (v j) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Sit × KeyInfo × Vals => decide (y.1 = j ∧ y.2.1 = key))).2
    ⟨_, m, decide_eq_true ⟨rfl, rfl⟩⟩)
  have hy' := List.find?_some hy
  simp only [State.share, tb, Task.parties, mem_univ, if_true, hy, Option.map_some, (a y (List.mem_of_find?_eq_some hy)).2, (of_decide_eq_true hy').1]
variable (rid : Dig)
def Tag (lo hi : ℕ) (f : ℕ → Bytes) (x : Bytes) : Prop := ∃ i, lo ≤ i ∧ i < hi ∧ x = f i ∧ code rid x = .ofNat 256 i
def chain (c : ℕ) (first : Bytes) (common : ℕ → Bytes) (i : ℕ) : Bytes := if i = c then first else viewIn rid (i - 1) (common (i - 1 - c))
variable {rid}
theorem tag_view {lo hi c first common n} (a : lo ≤ c + n + 1) (b : c + n + 1 < hi) : Tag rid lo hi (chain rid c first common) (viewIn rid (c + n) (common n)) :=
  ⟨c + n + 1, a, b, by rw [chain, if_neg (by omega)]; simp, code_viewIn ..⟩
theorem clean {f₁ f₂ f₃ f₄ : ℕ → Bytes} {l : List Bytes} (u : ∀ x ∈ l, ((Tag rid 0 100 f₁ x ∨ Tag rid 200 204 f₃ x) ∨ Tag rid 100 120 f₂ x) ∨ Tag rid 120 125 f₄ x) :
    ¬ Clash (table rid) l := by
  rintro ⟨a, m, b, m', ne, e⟩
  have e := Ideal.mark_inj e
  rcases u a m with ((⟨i, a1, a2, a3, a4⟩ | ⟨i, a1, a2, a3, a4⟩) | ⟨i, a1, a2, a3, a4⟩) | ⟨i, a1, a2, a3, a4⟩ <;>
    rcases u b m' with ((⟨j, b1, b2, b3, b4⟩ | ⟨j, b1, b2, b3, b4⟩) | ⟨j, b1, b2, b3, b4⟩) | ⟨j, b1, b2, b3, b4⟩ <;>
    have := congrArg Fin.val (a4.symm.trans (e.trans b4)) <;> simp only [Fin.val_ofNat] at this <;>
    first | omega | exact ne (by rw [a3, b3, show i = j by omega])

def Ready : Prop := ∃ (rid : Dig) (tab : Wit.Tab kit) (S : Sc) (_ : S.g = fineTable) (L : Low2 Below S.g (table rid)) (T₁ T₂ : Table Tri) (rid₂ wd : _)
    (κ : PrepResult Tri) (p : Sit → ReadyBatch) (x : ℕ → Moulin.Fp) (r₀ : Report) (f₁ f₂ f₃ : ℕ → Bytes) (ν : Sit → Bytes) (parts : List Bytes) (f cl : Sit → ℕ) (pk : Sit → Bytes),
  Mach2 S.g T₁ T₂ rid rid₂ wd tab (table rid) L ∧ S.t = tb S.key ∧ S.N = 2 ∧ S.key.committee = 0 ∧ S.key.t = 0 ∧ S.κ = (fun _ => κ) ∧ S.fin = (fun j => some (p j)) ∧
  S.sto = none ∧ S.before.length = 1 ∧ (S.r 3).word = 0 ∧ (∃ c : ℕ → Vals, c 0 = 0 ∧ ∀ j, S.own j .key = curve 1 c (Tri.point j)) ∧
  (∀ (s : State Tri) A, (∀ j, (j, S.key, S.v j) ∈ s.stored) → s.Consistent A S.key 0) ∧
  κ.revealed 0 = some x ∧ (∀ g < 2816, x g = 0) ∧ More.Lined S.own ∧ S.Quiet ∧ (∀ j k, (S.own j (.nonce 0) k).2 = 0) ∧
  ((∀ i j, T₂ i j .online = 0) ∧ ∀ j, S.own j .macKeys = 0 ∧ S.own j (.nonce 0) = 0 ∧ S.own j .pad = 0) ∧
  (∀ j, (p j).key = S.key ∧ (p j).A = 0 ∧ (p j).image 0 ≠ none ∧ ∀ i, (p j).maskedKey = (p i).maskedKey) ∧ (∀ j : Sit, (.ofNat 256 (Tri.point j) : Fin 256) ∈ (parts.getD 6 []).tail) ∧ r₀.Reads ∧ r₀.rho = S.key.rho ∧ r₀.t = S.key.t ∧
  Tag rid 200 204 f₃ (keyIn S.g (table rid) r₀) ∧ Tag rid 200 204 f₃ (imageIn S.g r₀) ∧ Tag rid 200 204 f₃ (holdsIn r₀) ∧
  Here L tab ν (fun _ _ => []) parts f cl 100 false r₀ (fun y => (Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) pk 6 19 ∅
theorem ready : Ready := by
  obtain ⟨S₁, rid, g₁, t₁, N₁, s₁, F₁, own₁, wide, home, T0, ⟨Ky, Ky0, hKy⟩, rep⟩ := key_full
  obtain ⟨S₂, κ, p, x, g₂, t₂, N₂, s₂, k₂, v₂, wd₂, κ₂, fin₂, F₂, own₂, hx, hx0, lined, quiet, nx0, zero, hp⟩ := batch_run S₁.key S₁.v home hKy
  obtain ⟨S', eS⟩ : ∃ S' : Sc, S₂ = { S' with g := S₁.g } := ⟨S₂, set_g (g₂.trans g₁.symm)⟩
  obtain ⟨p₁, ok₁⟩ := F₁.ok
  obtain ⟨p₂, ok₂⟩ := F₂.ok
  subst eS
  set S₂ : Sc := { S' with g := S₁.g }
  let h := table rid
  obtain ⟨tab, L, M⟩ := Mach.machine2 S₁.g S₁.T S₂.T rid (Ideal.mark rid 100) S₁.wd h F₁.early.1 F₂.early.1 (g₁ ▸ wide) (by
    simp [Ideal.mark, List.ofFn_succ])
  obtain ⟨pk, m₀, first, ky, c₀, room⟩ := M.first
  let data := rosterOf pk; let y := hashOf h "cohort" [data]
  let r₀ : Report := ⟨y, dgm rid 31, S₁.key.rho, S₁.key.t, []⟩
  let f₃ (i : ℕ) : Bytes := if i = 200 then encode [label "cohort", data] else if i = 201 then imageIn S₁.g r₀ else if i = 202 then keyIn S₁.g h r₀ else holdsIn r₀
  have k1 : Tag rid 200 204 f₃ (encode [label "cohort", data]) := ⟨200, by omega, by omega, rfl, code_roster _⟩
  have k2 : Tag rid 200 204 f₃ (keyIn S₁.g h r₀) := ⟨202, by omega, by omega, rfl, code_key _⟩
  have k3 : Tag rid 200 204 f₃ (imageIn S₁.g r₀) := ⟨201, by omega, by omega, rfl, code_image _⟩
  have k4 : Tag rid 200 204 f₃ (holdsIn r₀) := ⟨203, by omega, by omega, rfl, code_holds _⟩
  obtain ⟨m₁, mv, c₁, kp₁⟩ := walks.1 _ S₁.g h L.toLow { pk := pk } m₀ ky rfl rfl
  obtain ⟨d₁, r₁, q₁, tr₁⟩ := gate_roster M.sound (K := Tag rid 200 204 f₃) (d := { pk := pk }) (z := ({ pk := pk }, m₀)) (.first first) k1 ⟨rfl, rfl, rfl⟩ mv
  let w₁ : Wires Tri := { pk := pk, committees := [(0, data, y)] }
  obtain ⟨d₂, l, m₂, r₂, c₂, q₂, tr₂, fr⟩ := start_all (L := L) (t := S₁.t) (parts := keyTask y) (z := ⟨[], [], [], []⟩) (s := GameState.init.2) (w := w₁)
    (Q := Kept' (Tag rid 200 204 f₃) y []) (fun j d x b x' r q m => gate_key M.sound (data := data) rfl k1 r q m) r₁ (c₁.trans c₀) q₁
    (fun _ => ⟨ky, rfl, .inl ⟨rfl, t₁⟩⟩) (fun _ => room.trans kp₁.1) (by simp) F₁.kind.ok F₁.kind.old (by rw [t₁]; exact trio_on_zero) (fun _ => by rw [t₁]; rfl) (by simp) (by rw [t₁]; rfl)
  let ν (j : Sit) := (l j).nonce
  have ρ₁ : ridOf ν h (keyTask y) = List.ofFn rid := (congrArg (fun c => List.ofFn (Ideal.mark rid c)) (code_key_rid _)).trans (by rw [mark_zero])
  let R₁ (n : ℕ) := heard S₁.t (at' S₁.t n) (S₁.B n) ν (ridOf ν h (keyTask y)) (if n = 0 then some Fin.val else none)
  let A := S₁.on p₁ R₁ [] 3
  have pa₁ : passAt S₁.t = 23 := by rw [t₁]; rfl
  have okA : A.Ok := ok₁ R₁ [] 3 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl fun j s of _ z => by
    rw [enter_make (ρ := 0) t₁, z rfl]
    have : ((⟨S₁.t, A.past (passAt S₁.t)⟩ : Transcript Tri).reply 1).sid = rid := by
      refine (congrArg (·.sid) (A.past_reply (passAt S₁.t) 0 (by omega))).trans ?_
      funext n; simp only [A, Sc.on, R₁, heard, ρ₁]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [this, ← own₁]; rfl
  let f₁ := chain rid 0 (encode (label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν))) fun n => commonOf S₁.t (at' S₁.t n) (S₁.B n) ν
  obtain ⟨kr, kT⟩ := F₁.keyed t₁ N₁ s₁
  have P₁ : Passes (S := A) L tab ν (keyTask y) Fin.val (fun j => w₁.links.length + j) 0 true r₀ fun y => Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y :=
    ⟨M.sound, ⟨okA, .inl t₁, fun j => (fr j).2.2.2.2.2.2.2.2.2.2.1, fun i j e => by simpa [Fin.ext_iff] using e,
      .inl (by rw [show A.t = _ from t₁]; rfl), fun _ => rfl,
      fun l r p m e y z a b c d mk u => M.make l r p m e y z a (b.trans t₁) (fun _ => c (by rw [show A.t = _ from t₁]; rfl)) (d.trans ρ₁) mk (pa₁ ▸ u), M.next,
      fun _ _ _ _ u => (u (by rw [show A.t = _ from t₁]; rfl)).elim⟩,
      ρ₁.trans (by rw [dgm, show Fin.ofNat 256 0 = 0 from rfl, mark_zero]),
      fun n => by rw [show passAt A.t = 23 from pa₁, show A.sto = some 8 from s₁]; simp; omega, rfl, fun _ => ⟨t₁, N₁, rfl, rfl, kr, kT⟩,
      .inl ⟨0, le_rfl, by omega, (if_pos rfl).symm, code_key_rid _⟩, .inr k2, .inr k3, fun n u => .inl (tag_view (by omega) (by
        rw [show passAt A.t = 23 from pa₁, show A.N = 9 from N₁] at u; omega))⟩
  have mt₁ : Mates ν (fun j i => ((l j).sent i).1) (keyTask y) Fin.val A { w₁ with links := w₁.links ++ seats.map l } := fun i =>
    ⟨l i, by
      show List.find? _ (seats.map l) = _
      rw [Walk.find_seats _ _ _ i fun a => by by_cases e : a = i <;> simp [(fr a).1, (fr i).1, e, ν], if_pos (show i ∈ seats from List.mem_finRange i)],
      (fr i).2.2.2.2.1.trans (Nat.zero_add _), fun t0 => ⟨(fr i).2.2.1, fun j ne => ⟨rfl, ((fr i).2.2.2.2.2.2.2.2.2.2.2.2 t0).2 j ne.symm⟩⟩⟩
  obtain ⟨d₃, w₃, m₃, r₃, ⟨-, b₃, A₃, -, q₃⟩, g₃, -⟩ := here_all (pk := pk) (len := 3) P₁ ⟨d₂, _, m₂, r₂,
    mid_start (S := A) okA c₂ fr mt₁ rfl rfl rfl (by simp) ⟨by simp [GameState.init], fun e => by rw [show A.sto = _ from s₁] at e; cases e⟩ rfl,
    ⟨fun x m => .inr (q₂.1 x m), fun j => ⟨_, by rw [tr₂, tr₁]; exact at_seat [] _ j, ⟨rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, rfl, rfl, rfl, by simp [lvl], by simp [lvl]⟩⟩,
      q₂.2.1, by simp [q₂.2.2], fun j u => by simp [lvl] at u, by simp [w₁], rfl, rfl, by simp [w₁, seats_length], by simp [tr₂, tr₁, seats_length]⟩, by simp⟩
  have n28 : passAt A.t + A.N = 32 := by rw [show passAt A.t = 23 from pa₁, show A.N = 9 from N₁]
  rw [n28] at q₃ g₃
  have full (j) := g₃.full j fun _ => show 31 ≤ 32 by decide
  have late (j) : A.Passed (L.core m₃) j ∧ (j, S₁.key) ∈ (L.core m₃).2.reports ∧ (j, S₁.key, S₁.v j) ∈ (L.core m₃).2.stored := by
    have := (q₃ j).1
    revert this; rcases A₃ j with c | c <;> intro this
    · exact absurd this.1 (by rw [show passAt A.t = 23 from pa₁]; exact show ¬ 32 < 23 by decide)
    · obtain ⟨n, u, e⟩ := rep j
      have a : lvl 32 ∅ j - passAt A.t = 9 := by rw [show passAt A.t = 23 from pa₁]; rfl
      exact ⟨this.2.1, this.2.2.1 n (a ▸ u) e, this.2.2.2.1 8 (by omega) s₁⟩
  let parts := batchTask y r₀.name (Approvals.keyOf S₁.g h S₁.key.rho S₁.key.t)
  have nl : r₀.name.length = 64 := List.length_ofFn
  have tasks : ∀ a ∈ (L.core m₃).1.runs, a.transcript.task = .keygen 0 := fun a m => (b₃.tasks a m).elim id (·.trans t₁)
  obtain ⟨d₄, l', m₄, r₄, c₄, q₄, tr₄, fr'⟩ := start_all (L := L) (t := S₂.t) (parts := parts) (z := (L.core m₃).1) (s := (L.core m₃).2) (w := w₃)
    (Q := Kept' (fun y => Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) y d₃.disk)
    (fun j d x b x' r q m => gate_batch M.sound (r₀ := r₀) rfl ⟨hashOf_length .., nl⟩ ⟨.inr k2, .inr k3⟩ r q (fun e m => (g₃.disk e m).1) (full j).1 m) r₃ rfl
    ⟨g₃.seen, g₃.rosters, rfl⟩ (fun j => ⟨g₃.wire.1 ▸ ky, g₃.wire.1 ▸ g₃.wire.2.1, .inr (by
      obtain ⟨x, m, e⟩ := (full j).2
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Sit × Bytes × KeyInfo × (Sit → ℕ) => decide (x.1 = j))).2 ⟨x, m, decide_eq_true e⟩)
      have hx' := List.find?_some hx
      obtain ⟨a, b⟩ := g₃.recs x (List.mem_of_find?_eq_some hx)
      exact ⟨r₀.name, S₁.key, x.2.2.2, nl, home, by rw [hx, ← of_decide_eq_true hx', ← a, ← show _ = S₁.key from b], g₃.recs, by rw [g₃.wire.1], t₂⟩)⟩)
    (fun e => by rw [t₂] at e; cases e) b₃.len.le F₂.kind.ok F₂.kind.old (by rw [t₂]; rfl) (fun j => by rw [t₂, share_of (key := S₁.key) b₃.recs.1 (late j).2.2]; rfl)
    (fun a m => by rw [tasks a m, t₂]; simp [Task.cap, tb]) (by rw [t₂]; rfl)
  let ν' (j : Sit) := (l' j).nonce
  have mate (i : Sit) : ∃ x, (w₃.links ++ seats.map l').find? (fun x => decide (x.party = i ∧ ν' i = x.nonce)) = some x :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l' i, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)), decide_eq_true ⟨(fr' i).1, rfl⟩⟩)
  choose mt hm using mate
  have ρ₂ : ridOf ν' h parts = dgm rid 100 := congrArg (fun c => List.ofFn (Ideal.mark rid c)) (code_batch_rid _)
  let R₂ (n : ℕ) := heard S₂.t (at' S₂.t n) (S₂.B n) ν' (ridOf ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  let B := S₂.on p₂ R₂ [(A.I, 0)] 6
  have pa₂ : passAt S₂.t = 17 := by rw [t₂]; rfl
  have recs₂ {s : State Tri} (a : ∀ y ∈ s.stored, y.2.1 = S₁.key ∧ y.2.2 = S₁.v y.1) (b : ∀ j, (j, S₁.key, S₁.v j) ∈ s.stored) : B.Recs s :=
    ⟨show ∀ y ∈ s.stored, y.2.1 = S₂.key ∧ y.2.2 = S₂.v y.1 from k₂ ▸ v₂ ▸ a, fun _ => show ∀ j, (j, S₂.key, S₂.v j) ∈ s.stored from k₂ ▸ v₂ ▸ b⟩
  have okB : B.Ok := ok₂ R₂ [(A.I, 0)] 6 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.lookup_eq_none_iff.2 fun x m => by
      obtain rfl := List.mem_singleton.1 m
      simpa using fun e : B.I = A.I => by have : S₂.t = S₁.t := congrArg (·.1) e; rw [t₁, t₂] at this; cases this) fun j s of rc _ => by
    rw [enter_batch t₂]
    have : ((⟨S₂.t, B.past (passAt S₂.t)⟩ : Transcript Tri).reply 4).word = 0 :=
      congrArg (·.word) (B.past_reply (passAt S₂.t) 3 (by omega))
    have sh : s.share (tb S₁.key) j = some (S₁.v j) := share_of (v := S₁.v) (k₂ ▸ v₂ ▸ rc.1) (k₂ ▸ v₂ ▸ rc.2 s₂ j)
    rw [this, sh, Option.getD_some, ← own₂, κ₂]; rfl
  let f₂ := chain rid 100 (encode (label "rid" :: (parts ++ (univ.sort (· ≤ ·)).map ν'))) fun n => commonOf S₂.t (at' S₂.t n) (S₂.B n) ν'
  have n19 : passAt B.t + B.N = 19 := by rw [show passAt B.t = 17 from pa₂, show B.N = 2 from N₂]
  have P₂ : Passes (S := B) L tab ν' parts (fun i => (mt i).first) (fun j => w₃.links.length + j) 100 false r₀
      fun y => (Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y :=
    ⟨M.sound, ⟨okB, .inr ⟨_, home, t₂⟩, fun j => (fr' j).2.2.2.2.2.2.2.2.2.2.1, fun i j e => by simpa [Fin.ext_iff] using e, .inr n19, fun _ => rfl,
      fun l r p m e y z a b _ d mk u => M.batch l r p m e y z a ⟨_, home, b.trans t₂⟩ (d.trans ρ₂) mk (by
        rw [show B.wd = 0 from wd₂, Pi.zero_apply, ite_self] at u; exact u), M.next,
      fun l m _ a _ b c => ⟨m, M.owed zero.1 l m (by rw [a]; exact F₂.kind.new) ((c.trans (mask_dgm ..)) ▸ (far_dgm rid (.inr rfl)).1)
        ((c.trans (mask_dgm ..)) ▸ (far_dgm rid (.inr rfl)).2) ((b.trans ρ₂) ▸ (far_dgm rid (.inl rfl)).1) ((b.trans ρ₂) ▸ (far_dgm rid (.inl rfl)).2),
        rfl, le_rfl, le_rfl⟩⟩,
      ρ₂, fun n => by rw [show B.sto = none from s₂]; simp, rfl, nofun,
      .inr ⟨100, le_rfl, by omega, (if_pos rfl).symm, code_batch_rid _⟩, .inl (.inr k2), .inl (.inr k3),
      fun n u => .inr (tag_view (by omega) (by rw [n19] at u; omega))⟩
  have H := here_all (ct := fun _ _ => []) (pk := pk) (len := 6) P₂ ⟨d₄, _, m₄, r₄,
    mid_start (S := B) okB c₄ fr' (fun i => ⟨_, hm i, rfl, fun e => by rw [show B.t = _ from t₂] at e; cases e⟩) b₃.tables (late ⟨0, by decide⟩).1.1
      (by rw [b₃.len]; rfl) tasks (recs₂ b₃.recs.1 fun j => (late j).2.2) b₃.met,
    ⟨fun x m => .inl (q₄.1 x m), fun j => ⟨_, by
        rw [tr₄, show w₃.links.length = d₃.traces.length from g₃.wire.2.2.1.trans g₃.wire.2.2.2.symm]; exact at_seat _ _ j,
        ⟨rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, rfl, rfl, rfl, nofun, nofun⟩⟩, q₄.2.1, fun e m => ⟨(g₃.disk e (q₄.2.2 ▸ m)).1, nofun⟩,
      fun j _ => ⟨q₄.2.2 ▸ (full j).1, (full j).2⟩, fun x m => (g₃.recs x m).imp_right (·.trans k₂.symm), g₃.wire.1, g₃.wire.2.1,
      by simp [g₃.wire.2.2.1, seats_length], by simp [tr₄, g₃.wire.2.2.2, seats_length]⟩, fun _ j => by
      rw [c₄, show B.key = _ from k₂]; exact (late j).2.1⟩
  rw [n19] at H
  exact ⟨rid, tab, B, g₁, L, _, _, _, _, κ, p, x, r₀, f₁, f₂, f₃, ν', parts, _, _, pk, M, t₂.trans (congrArg tb k₂.symm), N₂, k₂ ▸ home, k₂ ▸ T0, κ₂, fin₂, s₂,
    rfl, rfl, ⟨_, Ky0.1, fun j => by rw [show B.own j = _ from own₂ j, update_self, hKy, More.cut_line]⟩,
    fun s A u => More.whole_tag A (k₂ ▸ T0) Ky0.1 Ky0.2 fun j _ => by
      rw [show B.key.committee = 0 from k₂ ▸ home, show Tri.f 0 = 1 from rfl, ← hKy, ← congrFun v₂ j]; exact u j, hx, hx0, lined, quiet, nx0, zero,
    fun j => ⟨(hp j).1.trans k₂.symm, (hp j).2⟩, show ∀ j : Sit, (.ofNat 256 (Tri.point j) : Fin 256) ∈ (counted [1, 2, 3]).tail by decide,
    ⟨hashOf_length .., nl, .inl rfl⟩, congrArg (·.rho) k₂.symm, congrArg (·.t) k₂.symm, k2, k3, k4, H⟩
end MoulinHelped.ByteMove.Run.Sign
