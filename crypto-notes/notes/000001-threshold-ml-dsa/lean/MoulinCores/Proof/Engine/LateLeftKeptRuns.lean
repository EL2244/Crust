import MoulinCores.Proof.Engine.LateLeftCells

/-! # The steps of the functionality keep what holds of runs and records -/
noncomputable section
namespace MoulinCores.Run.LateLeft.Kept
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Unread
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}

theorem put_apply {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  unfold Setting.put
  by_cases a : j = i
  · subst a
    by_cases c : m = n
    · subst c; simp
    · simp [update_of_ne c, c]
  · simp [update_of_ne a, a]

/-- A step that starts nobody. -/
structure Step (X : F.Rules C C') (f f' : (F.setting C C').Func) : Prop where
  runs : Runs X f'
  count : f'.count = f.count
  salt : f'.salt = f.salt
  back : ∀ rid B', f'.records rid = some B' → ∃ B, f.records rid = some B ∧ B'.x = B.x ∧ (∀ j, B'.priv j = none ↔ B.priv j = none) ∧
    ∀ j r, B'.given j r = none → B.given j r = none
  stays : ∀ j m rid, On (f'.stand j m) rid → On (f.stand j m) rid
  passed : ∀ j m out, f'.stand j m = .passed out → f.stand j m = .passed out ∨
    ∃ rid B', On (f.stand j m) rid ∧ f'.records rid = some B' ∧ ∀ o, B'.x = .inl o → ¬ Waits B' o j
variable {f f' f'' : (F.setting C C').Func}
theorem Step.pending (h : Step X f f') {o j} : Pending f' o j → Pending f o j := by
  rintro ⟨rid, B₁, e, x, v⟩
  obtain ⟨B₀, a, b, c, d⟩ := h.back rid B₁ e
  exact ⟨rid, B₀, a, b ▸ x, v.1, v.2.1, fun z => v.2.2.1 ((c j).2 z), d j _ v.2.2.2⟩
/-- Records and runs stay. -/
theorem same (h : Runs X f) (i : Inv X f') (hr : f'.records = f.records) (hd : f'.stand = f.stand) (hc : f'.count = f.count)
    (hs : f'.salt = f.salt) : Step X f f' where
  runs := ⟨i, hr ▸ h.fresh, hr ▸ h.honest, hr ▸ hd ▸ h.started, hr ▸ hd ▸ h.joined, hr ▸ hd ▸ h.going, hd ▸ h.one⟩
  count := hc
  salt := hs
  back _ B e := ⟨B, hr ▸ e, rfl, fun _ => .rfl, fun _ _ => id⟩
  stays _ _ _ e := hd ▸ e
  passed _ _ _ e := .inl (hd ▸ e)
theorem refl (h : Runs X f) : Step X f f := same h h.inv rfl rfl rfl rfl
theorem Step.trans (a : Step X f f') (hd : f'.stand = f.stand) (b : Step X f' f'') : Step X f f'' where
  runs := b.runs
  count := b.count.trans a.count
  salt := b.salt.trans a.salt
  back rid B₂ e := by
    obtain ⟨B₁, e', x', p', g'⟩ := b.back rid B₂ e
    obtain ⟨B₀, e, x, p₀, g⟩ := a.back rid B₁ e'
    exact ⟨B₀, e, x'.trans x, fun j => (p' j).trans (p₀ j), fun j r z => g j r (g' j r z)⟩
  stays j m rid e := a.stays j m rid (b.stays j m rid e)
  passed j m out e := hd ▸ b.passed j m out e
theorem ends (h : Runs X f) (i n) : Step X f { f with stand := put f.stand i n .over } := by
  have st (j m y) (e : put f.stand i n .over j m = y) (hy : y ≠ .over) : f.stand j m = y := (put_cases e).resolve_left (Ne.symm hy)
  have onto (j m rid) (e : On (put f.stand i n .over j m) rid) : On (f.stand j m) rid :=
    e.imp (st j m _ · nofun) (·.imp fun _ z => st j m _ z nofun)
  exact ⟨⟨h.inv.same rfl id (fun _ => .inl) fun j m y e => (put_cases e).elim (fun a => .inr (.inl a.symm)) .inl, h.fresh, h.honest,
    fun j m rid B e => h.started j m rid B (onto j m rid e), fun j m rid B e => h.joined j m rid B (st j m _ e nofun),
    fun j m rid r B e => h.going j m rid r B (st j m _ e nofun), fun j m m' rid e e' => h.one j m m' rid (onto j m rid e) (onto j m' rid e')⟩,
    rfl, rfl, fun _ B e => ⟨B, e, rfl, fun _ => .rfl, fun _ _ => id⟩, onto, fun j m out e => .inl (st j m _ e nofun)⟩
/-- One record changes, and the state of one run on it. -/
theorem note (h : Runs X f) {rid B B' i n y} (hB : f.records rid = some B) (hr : f'.records = update f.records rid (some B'))
    (hx : B'.x = B.x) (hq : B'.req = B.req) (hp : ∀ j, B'.priv j = none ↔ B.priv j = none) (hk : f'.known = f.known)
    (hc : f'.count = f.count) (hs : f'.salt = f.salt) (hd : f'.stand = put f.stand i n y)
    (hg : ∀ j r, B'.given j r = none → B.given j r = none)
    (hy : (y = f.stand i n ∧ B'.given = B.given) ∨ On (f.stand i n) rid ∧ (∀ j, j ≠ i → B'.given j = B.given j) ∧
      ((∃ r, y = .going rid r ∧ B.Joined ∧ ∀ r', r ≤ r' → B'.given i r' = none) ∨
        ∃ out, y = .passed out ∧ ∀ o, B'.x = .inl o → ¬ Waits B' o i)) : Step X f f' := by
  have now : f'.records rid = some B' := by rw [hr, update_self]
  have hj : B.Joined → B'.Joined := fun J j a b => by
    have := J j (hq ▸ a) b
    rw [Option.isSome_iff_ne_none] at this ⊢; exact fun z => this ((hp j).1 z)
  have cases' (rid' B₁) (e : f'.records rid' = some B₁) : (rid' = rid ∧ B₁ = B') ∨ rid' ≠ rid ∧ f.records rid' = some B₁ := by
    by_cases a : rid' = rid
    · subst a; exact .inl ⟨rfl, Option.some.inj (e.symm.trans now)⟩
    · exact .inr ⟨a, by rwa [hr, update_of_ne a] at e⟩
  have st (j m) : f'.stand j m = f.stand j m ∨ (j = i ∧ m = n ∧ f'.stand j m = y ∧ y ≠ f.stand i n) := by
    rw [hd, put_apply]; split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; exact (Classical.em _).imp id fun z => ⟨rfl, rfl, rfl, z⟩
    · exact .inl rfl
  have onto (j m rid') (e : On (f'.stand j m) rid') : On (f.stand j m) rid' := by
    rcases st j m with a | ⟨rfl, rfl, a, b⟩
    · rwa [a] at e
    · rw [a] at e
      rcases hy with c | ⟨c, -, ⟨r, rfl, -⟩ | ⟨out, rfl, -⟩⟩
      · exact absurd c.1 b
      · rcases e with e | ⟨_, e⟩ <;> cases e; exact c
      · rcases e with e | ⟨_, e⟩ <;> cases e
  have giv (j m) (a : f'.stand j m = f.stand j m) (e : On (f.stand j m) rid) : B'.given j = B.given j ∨ (j = i ∧ m = n) := by
    rcases hy with c | ⟨c, d, -⟩
    · exact .inl (by rw [c.2])
    · by_cases z : j = i
      · subst z; exact .inr ⟨rfl, h.one j m n rid e c⟩
      · exact .inl (d j z)
  refine ⟨⟨h.inv.note hB hr hx hq hj hk (fun j e => hs ▸ e) fun j m z e => ?_, fun rid' B₁ j e a r => ?_, fun rid' B₁ j e a => ?_,
    fun j m rid' B₁ o e => ?_, fun j m rid' B₁ o e r => ?_, fun j m rid' r B₁ o e r' le => ?_,
    fun j m m' rid' e e' => h.one j m m' rid' (onto j m rid' e) (onto j m' rid' e')⟩, hc, hs, fun rid' B₁ e => ?_, onto, fun j m out e => ?_⟩
  · rcases st j m with a | ⟨rfl, rfl, a, b⟩
    · exact .inl (a ▸ e)
    · rcases hy with c | ⟨-, -, ⟨r, c, J, -⟩ | ⟨out, c, -⟩⟩
      · exact absurd c.1 b
      · exact .inr (.inr (.inr (.inr ⟨hj J, r, e ▸ a.trans c⟩)))
      · exact .inr (.inr (.inl ⟨out, e ▸ a.trans c⟩))
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · have z := (hp j).1 a
      rcases hy with c | ⟨c, d, -⟩
      · rw [c.2]; exact h.fresh _ B j hB z r
      · rw [d j fun w => h.started i n _ B c hB (w ▸ z)]; exact h.fresh _ B j hB z r
    · exact h.fresh rid' B₁ j e a r
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · exact h.honest _ B j hB fun z => a ((hp j).2 z)
    · exact h.honest rid' B₁ j e a
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · exact fun z => h.started j m _ B (onto j m _ o) hB ((hp j).1 z)
    · exact h.started j m rid' B₁ (onto j m _ o) e
  · rcases st j m with a | ⟨rfl, rfl, a, b⟩
    · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · rcases giv j m a (.inl (a ▸ o)) with c | ⟨rfl, rfl⟩
        · rw [c]; exact h.joined j m _ B (a ▸ o) hB r
        · have z : y = .joined rid' := by rw [hd, put_apply, if_pos ⟨rfl, rfl⟩] at o; exact o
          rcases hy with c | ⟨-, -, ⟨r, c, -⟩ | ⟨out, c, -⟩⟩
          · rw [c.2]; exact h.joined j m _ B (a ▸ o) hB r
          · cases z.symm.trans c
          · cases z.symm.trans c
      · exact h.joined j m rid' B₁ (a ▸ o) e r
    · rcases hy with c | ⟨-, -, ⟨r, c, -⟩ | ⟨out, c, -⟩⟩
      · exact absurd c.1 b
      · cases o.symm.trans (a.trans c)
      · cases o.symm.trans (a.trans c)
  · by_cases z : j = i ∧ m = n
    · obtain ⟨rfl, rfl⟩ := z
      have z : y = .going rid' r := by rw [hd, put_apply, if_pos ⟨rfl, rfl⟩] at o; exact o
      rcases hy with c | ⟨-, -, ⟨r₀, c, -, d⟩ | ⟨out, c, -⟩⟩
      · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
        · rw [c.2]; exact h.going j m _ r B (c.1 ▸ z) hB r' le
        · exact h.going j m rid' r B₁ (c.1 ▸ z) e r' le
      · cases z.symm.trans c
        obtain rfl := Option.some.inj (e.symm.trans now)
        exact d r' le
      · cases z.symm.trans c
    · have a : f'.stand j m = f.stand j m := by rw [hd, put_apply, if_neg z]
      rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · rw [(giv j m a (.inr ⟨r, a ▸ o⟩)).resolve_right z]; exact h.going j m _ r B (a ▸ o) hB r' le
      · exact h.going j m rid' r B₁ (a ▸ o) e r' le
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · exact ⟨B, hB, hx, hp, hg⟩
    · exact ⟨B₁, e, rfl, fun _ => .rfl, fun _ _ => id⟩
  · rcases st j m with a | ⟨rfl, rfl, a, b⟩
    · exact .inl (a ▸ e)
    · rcases hy with c | ⟨c, -, ⟨r, d, -⟩ | ⟨out', -, d⟩⟩
      · exact absurd c.1 b
      · cases e.symm.trans (a.trans d)
      · exact .inr ⟨rid, B', c, now, d⟩
theorem put_self {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n) : s = put s i n (s i n) := by simp [Setting.put]

theorem adversary_step (g : Given X) (h : Runs X f) (z) : Leaves (fun r => Step X f r.2) (adversary X.matching z f) := by
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ => refl h)
  | fix k => exact same h (h.inv.same rfl (fun _ => rfl) (fun _ => .inl) fun _ _ _ => .inl) rfl rfl rfl rfl
  | points => exact refl h
  | «show» rid places => exact refl h
  | go i n =>
    show Step X f _
    split
    · split
      · rename_i rid hs _ B hB
        split_ifs with c
        · exact note h hB (by rw [← hB, update_eq_self]) rfl rfl (fun _ => .rfl) rfl rfl rfl rfl (fun _ _ => id)
            (.inr ⟨.inl hs, fun _ _ => rfl, .inl ⟨1, rfl, c, fun r' _ => h.joined i n rid B hs hB r'⟩⟩)
        · exact refl h
      · exact refl h
    · exact refl h
  | name rid e =>
    show Step X f _
    split
    · rename_i B hB
      split_ifs
      · obtain ⟨j, -⟩ := honest_signer g (h.inv.records rid B hB).2.choose.crew
        exact note h hB rfl rfl rfl (fun _ => .rfl) rfl rfl rfl (put_self _ j 0) (fun _ _ => id) (.inl ⟨rfl, rfl⟩)
      · exact refl h
    · exact refl h
  | spoil rid =>
    show Step X f (Prod.snd _)
    split
    · rename_i B hB
      obtain ⟨-, o, -, -, hr⟩ := h.inv.records rid B hB
      rw [if_neg fun c => c.1 (hr ▸ g.sealed o)]; exact refl h
    · exact refl h
  | enter i n e offset =>
    simp only [adversary]
    split
    · rename_i rid r y hs hy
      split
      · rename_i B hB
        split
        · split_ifs with c
          · obtain ⟨B', hB', hj⟩ := h.inv.going i n rid r hs
            obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
            refine leaves_map (leaves_all _ fun u => note h hB rfl rfl rfl (fun _ => .rfl) rfl rfl rfl rfl (fun j r' e => ?_)
              (.inr ⟨.inr ⟨r, hs⟩, fun j a => funext fun r' => ?_, .inl ⟨r + 1, rfl, hj, fun r' le => ?_⟩⟩))
            · exact (put_cases e).resolve_left nofun
            · exact (put_apply ..).trans (if_neg fun d => a d.1)
            · exact (put_apply ..).trans ((if_neg fun d => by omega).trans (h.going i n rid r B' hs hB r' (by omega)))
          · exact refl h
        · exact refl h
      · exact refl h
    · exact refl h
  | judge i n o =>
    show Step X f _
    dsimp only
    split
    · split
      · rename_i rid r g' e got y hs _ B hB
        split
        · split_ifs with c
          · refine note h hB rfl rfl rfl (fun _ => .rfl) rfl rfl rfl rfl (fun _ _ => id)
              (.inr ⟨.inr ⟨r, hs⟩, fun _ _ => rfl, .inr ⟨_, rfl, fun o hx w => ?_⟩⟩)
            obtain ⟨-, o', hx', -, hr⟩ := h.inv.records rid B hB
            obtain rfl : o' = o := Sum.inl.inj (hx'.symm.trans hx)
            obtain ⟨e', he, -⟩ := c.1.2.2.2.1 i (by rw [hr]; exact (g.frame.roles o'.crew).1 w.2.1) (h.honest rid B i hB w.2.2.1) o'.sends sends_pos
              (by rw [hr]; exact Nat.le_succ_of_le (Depth.sends _ w.1))
            cases he.symm.trans w.2.2.2
          · exact ends h i n
        · exact ends h i n
      · exact ends h i n
    · exact ends h i n
    · exact ends h i n
    · exact refl h

theorem adv_step (g : Given X) (h : Runs X f) (z) : Leaves (fun r => Step X f r.2) (adv X z f) := by
  rcases adv_form (X := X) z f with e | ⟨-, t, e⟩ <;> rw [e]
  · exact adversary_step g h z
  · refine leaves_map (leaves_mono (adversary_step (f := withHid t f) g ⟨h.inv.hid t, h.2, h.3, h.4, h.5, h.6, h.7⟩ z) fun r a => ?_)
    exact ⟨⟨a.runs.inv.hid _, a.runs.2, a.runs.3, a.runs.4, a.runs.5, a.runs.6, a.runs.7⟩, a.2, a.3, a.4, a.5, a.6⟩

/-- What an accepted start changes. -/
structure Began (f f' : (F.setting C C').Func) (i : p.Party) (o : F.Order) (rid : F.Dg) (B' : (F.setting C C').Record) : Prop where
  records : f'.records = update f.records rid (some B')
  x : B'.x = .inl o
  stand : f'.stand = put f.stand i (f.count i) (.joined rid)
  salt : f.salt i ≠ none
  old : ∀ j, j ≠ i → B'.priv j ≠ none → ∃ B, f.records rid = some B ∧ B.x = .inl o ∧ B.priv j ≠ none ∧ B'.given j = B.given j
/-- What a start changes. -/
def Starts (X : F.Rules C C') (f : (F.setting C C').Func) (i : p.Party) (o : F.Order) (r : Option (F.Dg × ℕ) × (F.setting C C').Func) : Prop :=
  Runs X r.2 ∧ r.2.count = f.count ∧ (∀ j, r.2.salt j ≠ none → f.salt j ≠ none) ∧ match r.1 with
    | none => r.2.records = f.records ∧ r.2.stand = f.stand
    | some b => r.2.salt i = none ∧ ∃ B', Began f r.2 i o b.1 B'
theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {x : Prog Q R α} (a : Leaves P x) (b : Leaves P' x) :
    Leaves (fun r => P r ∧ P' r) x := by
  induction x with
  | ret => exact ⟨a, b⟩
  | draw _ _ ih => exact fun c => ih c (a c) (b c)
  | ask _ _ ih => exact fun c => ih c (a c) (b c)
/-- A record that `i` joins. -/
theorem began (h : Runs X f) (hi : Inv X f') {i rid} {B₀ : (F.setting C C').Record} {w} (hs : f.salt i ≠ none)
    (hB : f.records rid = some B₀ ∨ f.records rid = none ∧ (∀ j, B₀.priv j = none) ∧ ∀ j r, B₀.given j r = none) (hp : B₀.priv i = none)
    (hr : f'.records = update f.records rid (some { B₀ with priv := update B₀.priv i (some w) }))
    (hd : f'.stand = put f.stand i (f.count i) (.joined rid)) : Runs X f' := by
  have cases' (rid' B₁) (e : f'.records rid' = some B₁) :
      (rid' = rid ∧ B₁ = { B₀ with priv := update B₀.priv i (some w) }) ∨ rid' ≠ rid ∧ f.records rid' = some B₁ := by
    by_cases a : rid' = rid
    · subst a; rw [hr, update_self] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
    · exact .inr ⟨a, by rwa [hr, update_of_ne a] at e⟩
  have fresh (j) (a : B₀.priv j = none) (r) : B₀.given j r = none := hB.elim (h.fresh _ _ j · a r) fun b => b.2.2 j r
  have there {j m} (o : On (f.stand j m) rid) : f.records rid = some B₀ := hB.elim id fun b => by
    rcases o with o | ⟨r, o⟩
    · obtain ⟨_, e⟩ := h.inv.joined j m rid o; cases e.symm.trans b.1
    · obtain ⟨_, e, -⟩ := h.inv.going j m rid r o; cases e.symm.trans b.1
  have st (j m) : f'.stand j m = f.stand j m ∨ (j = i ∧ m = f.count i ∧ f'.stand j m = .joined rid) := by
    rw [hd, put_apply]; split_ifs with c
    exacts [.inr ⟨c.1, c.2, rfl⟩, .inl rfl]
  have onto {j m rid'} (e : On (f'.stand j m) rid') : On (f.stand j m) rid' ∨ (j = i ∧ m = f.count i ∧ rid' = rid) := by
    rcases st j m with a | ⟨a, b, c⟩
    · exact .inl (a ▸ e)
    · rw [c] at e; rcases e with e | ⟨_, e⟩ <;> cases e; exact .inr ⟨a, b, rfl⟩
  refine ⟨hi, fun rid' B₁ j e a r => ?_, fun rid' B₁ j e a => ?_, fun j m rid' B₁ o e => ?_, fun j m rid' B₁ o e r => ?_,
    fun j m rid' r B₁ o e r' le => ?_, fun j m m' rid' e e' => ?_⟩
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · by_cases z : j = i
      · exact fresh j (z ▸ hp) r
      · exact fresh j (by simpa [update_of_ne z] using a) r
    · exact h.fresh rid' B₁ j e a r
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · by_cases z : j = i
      · exact z ▸ (h.inv.salt i hs).2
      · have a : B₀.priv j ≠ none := by simpa [update_of_ne z] using a
        exact hB.elim (h.honest _ _ j · a) fun b => absurd (b.2.1 j) a
    · exact h.honest rid' B₁ j e a
  · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨n, e⟩
    · by_cases z : j = i
      · subst z; simp
      · rcases onto o with a | a
        · simpa [update_of_ne z] using h.started j m _ B₀ a (there a)
        · exact absurd a.1 z
    · exact h.started j m rid' B₁ ((onto o).resolve_right fun a => n a.2.2) e
  · rcases st j m with a | ⟨rfl, -, a⟩
    · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · exact h.joined j m _ B₀ (a ▸ o) (there (.inl (a ▸ o))) r
      · exact h.joined j m rid' B₁ (a ▸ o) e r
    · cases o.symm.trans a
      rcases cases' _ B₁ e with ⟨-, rfl⟩ | ⟨n, -⟩
      exacts [fresh j hp r, absurd rfl n]
  · rcases st j m with a | ⟨-, -, a⟩
    · rcases cases' rid' B₁ e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · exact h.going j m _ r B₀ (a ▸ o) (there (.inr ⟨r, a ▸ o⟩)) r' le
      · exact h.going j m rid' r B₁ (a ▸ o) e r' le
    · cases o.symm.trans a
  · rcases onto e with a | ⟨rfl, a, rfl⟩ <;> rcases onto e' with b | b
    · exact h.one j m m' rid' a b
    · obtain ⟨rfl, -, rfl⟩ := b; exact absurd hp (h.started j m _ B₀ a (there a))
    · exact absurd hp (h.started j m' _ B₀ b (there b))
    · exact a.trans b.2.1.symm
theorem start_step (h : Runs X f) (i o w) : Leaves (Starts X f i o) (user X.profile (.start i (.inl o) w) f) := by
  have inv := leaves_mono (start_kept h.inv i o w) fun _ a => a.1
  refine leaves_mono (leaves_and inv (P' := fun r => Inv X r.2 → Starts X f i o r) ?_) fun _ a => a.2 a.1
  have stay (_ : Inv X f) : Starts X f i o (none, f) := ⟨h, rfl, fun _ => id, rfl, rfl⟩
  simp only [user]
  split
  · exact stay
  · rename_i y hy
    split_ifs with c
    · have hs : f.salt i ≠ none := by rw [c.2.1]; nofun
      have less (j) (e : update f.salt i none j ≠ none) : f.salt j ≠ none := by
        by_cases a : j = i
        · subst a; simp at e
        · rwa [update_of_ne a] at e
      refine leaves_bind (leaves_true _) fun rid _ => ?_
      show Inv X _ → Starts X f i o _
      split_ifs with d
      · intro hi
        cases hB : f.records rid with
        | some B =>
          rw [hB] at d hi
          simp only [Option.getD_some] at d hi ⊢
          exact ⟨began h hi hs (.inl hB) d.2 rfl rfl, rfl, less, update_self .., _, rfl, d.1, rfl, hs,
            fun j a b => ⟨B, hB, d.1, by simpa [update_of_ne a] using b, rfl⟩⟩
        | none =>
          rw [hB] at d hi
          simp only [Option.getD_none] at d hi ⊢
          exact ⟨began (B₀ := ⟨.inl o, y, _, _, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩) (w := w)
            h hi hs (.inr ⟨hB, fun _ => rfl, fun _ _ => rfl⟩) rfl rfl rfl, rfl, less, update_self .., _, rfl, rfl, rfl, hs,
            fun j a b => absurd (update_of_ne a (some w) fun _ => none) b⟩
      · exact fun hi => ⟨⟨hi, h.2, h.3, h.4, h.5, h.6, h.7⟩, rfl, less, rfl, rfl⟩
    · exact stay

end MoulinCores.Run.LateLeft.Kept
