import MoulinHelped.Sealed.OnBytes.Proof.CoreDealt
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}
open Both

theorem Both.Inv.free (h : w.Inv m) (A : Apart w.s.seen) {t x} (a : Tied w.s.seen t x x.th []) : w.u.Free x := fun y my e =>
  let ⟨_, _, u⟩ := h.static.sown y my; u.sown A h.static.seen.fun a e
theorem lefts_then {g : Fix G} {q : Steps G α} {s a s'} (f : α → Steps G β) (h : lefts g i q s = (a, s')) : lefts g i (q >>= f) s = lefts g i (f a) s' := by
  rw [lefts, runs_bind, show runs g true true true i q s = _ from h]
/-- The books after the deal of a process on the hash x.th. -/
theorem Both.Inv.dealt_at (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (A : Apart w.s.seen) {t x} (a : w.At i t x x.th []) : ∃ roots dealt bs z,
    let sown := w.u.sown ++ (places t i).map fun _ => (x, seeds w.g x); let w' := w.richer roots dealt bs (((x.th, i), w.msg t x []) :: w.B.said) z sown
    w'.Inv m ∧ w'.Known t x ∧ ∀ (c c' : Proc G) d l n n' y y' y'', c'.sown i = x → c'.t = t → c'.th = x.th →
      acts w.g (truly i c c' (.first n n') (.deal y y' y'')) (shell w.B d l) (w.z, w.u) = .pure ((.deal (w.msg t x [])
        ((places t i).map fun k => base w.g (.bindSeed (seeds w.g x k) x.nonce i k)) ((partners t i).map fun j => base w.g (.bindKey (runKey w.g w.K i j x.rid) x.rid (pairOf i j))),
        shell w'.B d l), z, w'.u) := by
  obtain ⟨roots, z₁, root, rt, h₁, e₁⟩ := h.rooted hG A a
  obtain ⟨dealt, base', z, dl, h₂, e₂⟩ := Both.Inv.replied (w := w.richer roots _ _ _ z₁ _) hG sd h₁ A a rt
  obtain ⟨rfl, hi, ad, td⟩ := id a
  refine ⟨roots, dealt, base', z, Both.Inv.more (w := w.richer roots dealt base' _ z _) h₂ A (.refl _) (.refl _) (.cons fun y u => ?_) (fun y c u => by rw [List.lookup_append, u]; rfl) rfl (List.Subset.refl _)
    h₂.static.good h₂.static.room (fun y u => (List.mem_append.1 u).elim (h.static.sown y) fun u => ?_) (fun v j y u => ?_) (fun _ _ _ _ _ _ _ _ => id)
    (fun _ _ _ => .inl) h₂.runs.dealt h₂.runs.roots h₂.runs.once, ⟨by rw [show dealt.lookup (x.rid, x.i) = _ from dl]; rfl, fun u => ?_⟩,
    fun c c' d l n n' y y' y'' s₁ s₂ s₃ => ?_⟩
  · rcases h.tags.true _ _ _ u with ⟨t', x', H, a', -, -, rfl, -⟩ | ⟨v₀, _, _, _, _, _, _, _, _, b, -, ld, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := At.same A a a'
      exact if_neg ((sent_nil (D := D) (g := w.g) (K := w.K) ad).stage ad).2.2.2.1
    · exact (ld.ne_tied A b.seen td).elim
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact ⟨rfl, t, td⟩
  · by_cases c : (v, j) = (x.th, x.i)
    · cases c; exact .inr ⟨t, x, a, (Option.some.inj ((lookup_at (L := w.B.said)).symm.trans u)).symm⟩
    · exact .inl ((lookup_ne c).symm.trans u)
  · obtain ⟨S, key, K, rfl⟩ := Admits.batched ad
    have : (0 : Fin 64) ∈ places (.batch S key K) x.i := by
      have := ad.1.2.2.2.1
      rw [places, if_pos u]
      exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (show 0 < K.attempts + _ by omega)⟩
    rw [List.lookup_append, Option.isSome_or, Bool.or_eq_true]
    refine .inr ?_
    cases v : places (.batch S key K) x.i with
    | nil => rw [v] at this; cases this
    | cons => simp
  · have r : c'.rid = x.rid := by rw [← s₁]; rfl
    have nn : c'.nonce = x.nonce := by rw [← s₁]; rfl
    have := acts_binding (g := w.g) (K := w.K) (b₀ := { shell w.B d l with roots := roots }) (b := { shell w.B d l with roots := roots, dealt := dealt, base := base' })
      hi h.static.shown c' (z := z) (u := w.u) (by rw [s₁]; exact h.free A td)
    replace this := (e₁ (shell w.B d l) c' rfl r s₂).trans ((e₂ { shell w.B d l with roots := roots } c' rfl rfl rfl rfl s₁).trans this)
    rw [s₁, s₂, r, nn, show dealt.lookup (x.rid, x.i) = _ from dl] at this
    refine (acts_then _ this).trans ((acts_then _ (acts_modify ..)).trans ?_)
    simp only [r, s₃, show dealt.lookup (x.rid, x.i) = _ from dl]; rfl

/-- The reply to round 1. -/
theorem step_first (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (nonces list) : w.Steps i run (.inr (.give p (.first nonces list))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.live ∧ a.depth = 0
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, nofun, fun _ => ?_⟩
    · simp only [Proc.take]; split_ifs with u v
      exacts [(go ⟨a, hl, u, v⟩).elim, rfl, rfl]
    · have sh := ok.1.mended (i := i) w.B
      simp only [Proc.take]; split_ifs with u v
      exacts [(go ⟨a, hl, by rw [sh.1] at u; exact u, sh.public.1 ▸ v⟩).elim, rfl, rfl]
  obtain ⟨a, hl, lv, d0⟩ := go
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · rw [hl] at u; cases u
  cases hl.symm.trans u
  obtain ⟨sh₀, ad, nr, st⟩ := id ok
  obtain ⟨t, s, n, pt, rfl⟩ : ∃ t s n pt, a = { t := t, source := s, nonce := n, parts := pt } := by
    refine (st lv).elim (fun e => ⟨_, _, _, _, e⟩) fun ⟨H, a₁, _, _, _, _, k⟩ => ?_
    have ad' : Admits (a.sown i).i (mine w.S.recs (a.sown i).i) a.t := ad
    have : a.memory.batch.isSome := k.elim (fun k => k.1 ▸ (k.2.1.stage ad').2.2.2.2.1) fun ⟨_, _, _, e, b, _, e', _⟩ => by
      rw [e, Option.isSome_iff_ne_none]; intro n; rw [(owned_at ad').2.2 n] at e'; cases e'
    simp [Proc.depth, this] at d0
  have sh := sh₀.mended (i := i) w.B
  obtain ⟨μ, e'⟩ : ∃ μ, w.B.mended i a' = { t := t, source := s, nonce := n, parts := pt, memory := μ } := ⟨_, sh.1.trans (by
    rw [show (w.B.mended i a').quick = fun _ => none from funext fun k => Option.not_isSome_iff_eq_none.1 (by rw [sh.2.2 k]; simp)])⟩
  have d' : (w.B.mended i a').depth = 0 := sh.public.1
  have hash (y) σ : rights w.g ((want (.hash y)).via (w.B.mock i)) σ = .pure (base w.g (.hash y.raw), σ) := (mock_want ..).trans (rights_cell ..)
  let q : Seen G := [(.inl (.part 0 0 ⟨none, none, i, []⟩), base w.g (.hash (.part [])))]
  by_cases bad : list i ≠ base w.g (.hash (.part [])) ∨ nonces i ≠ n
  · refine Both.steps_shell (wd := .nothing) (b := { t := t, source := s, nonce := n, parts := pt, live := false }) (s' := { w.s with seen := q ++ w.s.seen }) h hl hr ?_ fun A _ =>
      ⟨.nothing, { w.B.mended i a' with live := false }, w.B, w.z, w.u, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, fun _ _ => acts_pure .., ?_⟩
    · simp only [Proc.take, Proc.begin, Proc.depth, runs_bind, lefts]; exact (congrArg (runs _ _ _ _ _ · _) (if_pos bad)).trans rfl
    · rw [Proc.take, if_neg (by rw [e']; simp)]
      simp only [d', if_true, Proc.begin, Common.via_bind]
      rw [rights_then _ (hash ..), if_pos (by rw [e']; exact bad)]; rfl
    · exact (if_pos d').trans rfl
    · have g := (h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) (new := q) (x := .inr (.give p (.first nonces list))) (y := (.nothing, none))
        (fun y u => by rw [List.mem_singleton.1 u]; rfl) A
      have := g.seat (p := p) (a := { t := t, source := s, nonce := n, parts := pt, live := false }) (a' := aged (w.B.mended i a') { w.B.mended i a' with live := false }) hi
        ⟨⟨by rw [aged, if_pos (by exact d'), e'], sh.2⟩, ad, .tail _ nr, nofun⟩ (fun _ _ _ _ _ _ _ _ _ _ _ _ => nofun)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nofun)
      rw [seated_grown] at this; exact this
  push_neg at bad
  let us : Nonces G := ⟨only t.parties nonces, pt, (t.parties.sort (· ≤ ·)).map nonces⟩
  let ls : Listing G := { list with of := only t.parties list }
  let rid := base w.g (.hash (.rid pt us.row)); let th := base w.g (.hash (.view rid list.common list.row))
  let x : Sown G := ⟨i, s, th, rid, n⟩
  let new : Seen G := (.inl (.view rid {} ls), th) :: (.inl (.rid t us), rid) :: q
  have ad' : Admits x.i (mine w.S.recs x.i) t := ad
  obtain ⟨y₀, sent⟩ := sent_nil (D := D) (g := w.g) (K := w.K) ad'
  have stage := Core.Sent.stage (D := D) (g := w.g) (K := w.K) (H := []) ad' ⟨y₀, sent⟩
  have dep : ({ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A t x []).2 } : Proc G).depth = 1 := if_pos stage.2.2.2.2.1
  let b : Proc G := { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A t x []).2 }
  refine Both.steps_shell (wd := .deal (w.msg t x []) ((places t i).map fun k => base w.g (.bindSeed (seeds w.g x k) n i k))
    ((partners t i).map fun j => base w.g (.bindKey (runKey w.g w.K i j rid) rid (pairOf i j)))) (b := b) (s' := { w.s with seen := new ++ w.s.seen }) h hl hr ?_ fun A _ => ?_
  · have L := lefts_inner (D := D) (g := w.g) (i := i) { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th }
      (mine w.S.recs i) 0 th th 0 (.inl (.other (.task t))) { w.s with seen := new ++ w.s.seen }
    obtain ⟨e₁, e₂⟩ := begin_eq (D := D) (i := i) (o := ora w.g) (κ := streams w.g w.K i rid) (l := mine w.S.recs i) (c := 0) (c' := 0) (t := t)
      (τ := fun _ _ => 0) (ok := passing D w.g w.K w.s.made i th (faceOf {} 0))
    replace e₁ := e₁.trans sent
    replace e₂ : _ = (w.A t x []).2 := e₂
    dsimp only at L
    rw [madeBy, retag, e₁, e₂] at L
    dsimp only at L
    rw [if_neg (by rw [stage.2.2.2.2.2.2.2.2.1, stage.2.2.2.2.2.2.2.2.2.2.1 rfl]; simp), List.nil_append] at L
    have ms : w.msg t x [] = y₀ := by rw [Both.msg, msgAt, sent]; rfl
    rw [Proc.take, if_neg (by simp)]
    show lefts w.g i (Proc.begin _ i D _ nonces list) w.s = _
    unfold Proc.begin
    refine (lefts_then _ ((runs_want ..).trans (does_hash ..))).trans ?_
    rw [if_neg (by simp [bad.1, bad.2, Hashed.raw])]
    refine (lefts_then _ ((runs_want ..).trans (does_hash ..))).trans <| (lefts_then _ ((runs_want ..).trans (does_hash ..))).trans <|
      (lefts_then _ L).trans <| (lefts_then _ ((runs_want ..).trans (does_seeds ..))).trans <|
      (lefts_then _ (runs_mapM (v := fun k => base w.g (.bindSeed (seeds w.g x k) n i k)) _ fun _ _ => (runs_want ..).trans (does_pub ..))).trans <|
      (lefts_then _ (runs_mapM (v := fun j => base w.g (.bindKey (runKey w.g w.K i j rid) rid (pairOf i j))) _ fun j _ =>
        (lefts_then _ ((runs_want ..).trans (does_runKey ..))).trans ((runs_want ..).trans (does_pub ..)))).trans ?_
    simp only [e₁, e₂, ms]; rfl
  let e : Event (layered D) := .step i run (.inr (.give p (.first nonces list))) (.deal (w.msg t x []) ((places t i).map fun k => base w.g (.bindSeed (seeds w.g x k) n i k))
    ((partners t i).map fun j => base w.g (.bindKey (runKey w.g w.K i j rid) rid (pairOf i j))), stamp { t := t, source := s, nonce := n, parts := pt } b) []
  have g : (w.grown i p new e).Inv (m + 1) := h.grow (fun y u => by
    simp only [new, q, List.mem_cons, List.not_mem_nil, or_false] at u; rcases u with rfl | rfl | rfl <;> rfl) A
  have td : Tied (new ++ w.s.seen) t x x.th [] := .first us ls ((if_pos ad.2.2.1).trans bad.2)
    (List.mem_append_right _ nr) (.tail _ (.head _)) (.head _)
  have at' : (w.grown i p new e).At i t x x.th [] := ⟨rfl, hi, ad, td⟩
  obtain ⟨roots, dealt, bs, z, I, kn, T⟩ := Both.Inv.dealt_at (w := w.grown i p new e) hG sd g A at'
  let r' := Hop.eval (answers (ora w.g) 0 (fun _ _ => 0) (passing D w.g w.K w.B.made i th (faceOf μ 0)))
    (Sessions.step (V := V) D.level i w.shares 0 μ 0 (.inl (.other (.task t))))
  have shade : Kin (w.A t x []).1.1 r'.1.1 ∧ Shade (w.A t x []).2 r'.2 := shade_step (D := D) (i := i) (m := {}) (m' := μ) (by have := sh.2.1; rw [e'] at this; exact this)
    (by rw [shares, h.static.kept, mine]; simp only [List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl)
    nofun ⟨nofun, nofun, fun _ _ => rfl⟩
  obtain ⟨y₁, sent'⟩ : ∃ y, r'.1.1 = .sent y := by
    rcases shade.1 with ⟨-, u | ⟨_, u⟩⟩ | ⟨_, y, -, u⟩ | ⟨_, _, _, _, u, -⟩
    · cases sent.symm.trans u
    · cases sent.symm.trans u
    · exact ⟨y, u⟩
    · cases sent.symm.trans u
  let b' : Proc G := { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := r'.2 }
  have shb : Shadow b b' := ⟨rfl, shade.2, fun _ => rfl⟩
  have dep' : b'.depth = 1 := shb.public.1.trans dep
  have st₁ : stamp { t := t, source := s, nonce := n, parts := pt } b = some (t, rid, 0) := if_neg (by rw [dep]; simp)
  have mark : ages (w.S.log.add e) i rid = 0 :: ages w.S.log i rid := by simp only [e, st₁, ages, Log.add, List.filterMap_cons, and_self, if_true]
  refine ⟨.deal y₁ ((places t i).map fun _ => 0) ((partners t i).map fun _ => 0), b', _, z, _, w.fedX, w.opened, w.fedY, w.told, ?_, ?_,
    fun d l => T _ _ d l _ _ _ _ _ rfl rfl rfl, ?_⟩
  · rw [Proc.take, if_neg (by rw [e']; simp)]
    simp only [d', if_true, Proc.begin, Common.via_bind]
    rw [rights_then _ (hash ..), if_neg (by rw [e']; simp [bad.1, bad.2, Hashed.raw]), e']
    simp only [Common.via_bind]
    have m₁ := mock_mapM (g := w.g) (i := i) w.B (σ := (w.z, w.u)) (f := fun c => want (.pub (.bindSeed ((0 : Fin 64 → Dig) c) n i c))) (v := fun _ => 0)
      (places t i) fun _ => (mock_want ..).trans rfl
    have m₂ := mock_mapM (g := w.g) (i := i) w.B (σ := (w.z, w.u)) (f := fun j => do want (.pub (.bindKey (← want (.runKey j rid)) rid (pairOf i j)))) (v := fun _ => 0)
      (partners t i) fun _ => rfl
    refine (rights_then _ (hash ..)).trans <| (rights_then _ (hash ..)).trans <| (rights_then _ (rights_inner hi w.B h.static.shown ..)).trans <|
      (rights_then (a := 0) _ ((mock_want ..).trans rfl)).trans <| (rights_then _ m₁).trans <| (rights_then _ m₂).trans ?_
    show PMF.pure (some (match r'.1.1 with | .sent b => _ | _ => _, b'), _) = _
    rw [sent']
  · rw [st₁, e']; exact if_neg (by rw [dep']; simp)
  have ag : aged { t := t, source := s, nonce := n, parts := pt } b = { b with age := 1 } := by rw [aged, if_neg (by rw [dep]; simp)]
  have ag' : aged (w.B.mended i a') b' = { b' with age := 1 } := by rw [aged, if_neg (by rw [dep']; simp), e']
  have := I.seat (p := p) (a := { b with age := 1 }) (a' := { b' with age := 1 }) hi ⟨⟨rfl, shb.2⟩, ad, List.mem_append_right _ nr, fun _ => .inr ⟨[], at', nofun, kn, rfl,
      fun k u => by cases Nat.lt_one_iff.1 u; exact mark ▸ .head _, .inl ⟨rfl, ⟨y₀, sent⟩, rfl, fun _ => lookup_at, nofun, ad.2.2.1, fun _ c => ?_, fun _ => rfl⟩⟩⟩
    (fun f v₀ t' x' th' H c ts msg bg sd' ln _ _ er lt => ?_) fun v v₀ t' x' th' H c ts msg Y sp bg sm ln _ _ er lt => ?_
  · rw [ag, ag']; simp only [seated, grown, update_self, update_idem] at this; exact this
  · have := stage.2.1.1 c; unfold lockAt at this; split_ifs at this <;> cases this
  all_goals
    have bg₁ : (w.grown i p new e).Began i _ v₀ t' x' th' H c ts msg := ⟨bg.1, bg.2.1, bg.2.2.1, g.known A bg.1 bg.2.2.2.2.2.2.1, bg.2.2.2.2⟩
    have er : x'.rid = rid := er.symm
    have dup (u : 0 ∈ ages w.S.log i x'.rid) : False := by
      rw [er] at u ln; exact (List.nodup_cons.1 (mark ▸ ln : (0 :: ages w.S.log i rid).Nodup)).1 u
  · have old : w.Opened f v₀ i := by
      cases f
      swap; · exact sd'
      have ne : (v₀, i) ≠ (x.th, i) := fun u => by cases u; exact Led.ne_tied A bg.seen .first td
      show (w.B.said.lookup (v₀, i)).isSome
      rw [← lookup_ne (c := w.msg t x []) ne]; exact sd'
    exact (dup ((h.phases.opened _ _ _ _ _ _ _ _ _ _ (h.began_old A old bg₁) old).2.2.2.2.2.2.1 0 (Nat.succ_pos _))).elim
  · have A' : Apart w.s.seen := fun a u b u' => A a (List.mem_append_right _ u) b (List.mem_append_right _ u')
    obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 (show (w.B.spoke.lookup (v, i)).isSome from sp)
    obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c₀, b₀, -, sm₀, -⟩ := h.pads.record v i f u
    obtain ⟨rfl, -⟩ := Summed.one A (List.mem_append_right new b₀.seen) bg.seen (sm₀.grow (List.subset_append_right ..)) sm
    exact (dup ((h.told_line A' sp (b₀.back A bg₁) (h.summed_old A bg.seen sp sm)).1 0 (Nat.succ_pos _))).elim
end MoulinHelped.Sealed.OnBytes.Core
