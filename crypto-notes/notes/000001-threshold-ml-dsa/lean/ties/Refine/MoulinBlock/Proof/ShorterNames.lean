import Refine.MoulinBlock.Statement.Shorter
/-! # The names of key sessions at both sizes -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical _root_.Block.Joined.Layout
open _root_.MoulinUnaided (Layout.RowId Layout.Cand Layout.NumId Layout.Cmp Layout.Sign Layout.Blind Layout.Factors Layout.Mask Layout.Name
  Layout.Pr Layout.Atom Layout.Lab Layout.Out Layout.Kind)

/-- Each name of a key session keeps its text. A name that only a batch has goes to one that only a block has. -/
def upRow : Layout.RowId → RowId
  | .tag => .tag | .key b => .key b | .tie g => .tie g | .omega g => .omega g | .bits => .bits | .tz x => .tz x
  | .gate _ => .gate 0 | .cell _ => .cell 0 | .digit _ g => .digit 0 g | .cover _ g => .cover 0 g
theorem up_size (r : Layout.RowId) : r.size = (upRow r).size := by cases r <;> rfl
def upCand : Layout.Cand → Cand | .try _ c => .try 0 c | .key c => .key c
def upNum : Layout.NumId → NumId | .U _ j => .U 0 j | .cand c => .cand (upCand c)
theorem up_g (n : Layout.NumId) : n.g = (upNum n).g := by cases n <;> rfl
def upCmp : Layout.Cmp → Cmp | .th _ j => .th 0 j | .good c => .good (upCand c) | .cap x s => .cap x s
def upSign : Layout.Sign → Sign
  | .qm i j => .qm i j | .bit n i a => .bit (upNum n) (i.cast (up_g n)) a | .nb _ j => .nb 0 j | _ => .sg 0
def upBlind : Layout.Blind → Blind
  | .pair n i => .pair (upNum n) (i.cast (up_g n)) | .round c r j s => .round (upCmp c) r j s | .join _ c T => .join 0 c T
  | .gram i => .gram i
def upTwin : Layout.Factors → Factors | .gm b i => .gm b i | .lc .. => .line ⟨0, by decide⟩
def upMask : Layout.Mask → Mask
  | .key r u l => .key (upRow r) (u.cast (up_size r)) l | .mask r i => .mask (upRow r) (i.cast (up_size r))
  | .blind β => .blind (upBlind β) | .left τ => .left (upTwin τ) | .right τ => .right (upTwin τ) | .sg .. => .sg 0
  | .copy σ x => .copy 0 σ x | .tw i => .tw i
def upName : Layout.Name → Name
  | .sign s => .sign (upSign s) | .plain p => .plain p | .mask m => .mask (upMask m) | .source i => .source i
def upPr : Layout.Pr → Pr
  | .row r l i => .row (upRow r) l (i.cast (up_size r)) | .sign s => .sign (upSign s) | .blind β => .blind (upBlind β)
  | .twin τ => .twin (upTwin τ) | .sg .. => .sg 0 | .cross _ x => .cross 0 x | .sq i => .sq i | .tw i => .tw i
def upAtom : Layout.Atom → Atom | .cell x => .cell (upName x) | .prod p => .prod (upPr p) | .loose e p => .loose e p
def upLab : Layout.Lab → Lab
  | .tie m => .tie (upMask m) | .good c => .good (upCand c) | .o x => .o x | .Y l => .Y l | .Δ p => .Δ p | .cube i => .cube i
def upOut : Layout.Out → Out
  | .key r l => .key (upRow r) l | .mask r i => .mask (upRow r) (i.cast (up_size r))
  | .prod r l i => .prod (upRow r) l (i.cast (up_size r)) | .mt x => .mt x

variable {k : Kind} (hk : k.Deals)
include hk
theorem not_block : k ≠ .block := by rcases hk with rfl | rfl <;> nofun
theorem no_block (b) : ¬ (kindDown k).Block b := by rcases hk with rfl | rfl <;> rintro ⟨_, h, -⟩ <;> cases h
theorem keygen_iff : kindDown k = .keygen ↔ k = .keygen := by rcases hk with rfl | rfl <;> simp [kindDown]
theorem reshare_iff : kindDown k = .reshare ↔ k = .reshare := by rcases hk with rfl | rfl <;> simp [kindDown]
theorem down_deals : (kindDown k).Deals := by rcases hk with rfl | rfl; exacts [.inl rfl, .inr rfl]
theorem down_valid : (kindDown k).Valid := by rcases hk with rfl | rfl <;> trivial
theorem down_c : (kindDown k).c = k.c := by rcases hk with rfl | rfl <;> rfl

/-! ## A session has a name just if it has its image -/
theorem row_uses (r) : (upRow r).Uses k ↔ r.Uses (kindDown k) := by
  cases r <;> simp [upRow, RowId.Uses, Layout.RowId.Uses, not_block hk, no_block hk, keygen_iff hk, hk, down_deals hk]
theorem cand_uses (c) : (upCand c).Uses k ↔ c.Uses (kindDown k) := by
  cases c <;> simp [upCand, Cand.Uses, Layout.Cand.Uses, not_block hk, no_block hk, keygen_iff hk]
theorem num_uses (n) : (upNum n).Uses k ↔ n.Uses (kindDown k) := by
  cases n <;> simp [upNum, NumId.Uses, Layout.NumId.Uses, not_block hk, no_block hk, cand_uses hk]
theorem cmp_uses (c) : (upCmp c).Uses k ↔ c.Uses (kindDown k) := by
  cases c <;> simp [upCmp, Cmp.Uses, Layout.Cmp.Uses, not_block hk, no_block hk, cand_uses hk, keygen_iff hk]
theorem sign_uses (s) : (upSign s).Uses k ↔ s.Uses (kindDown k) := by
  cases s <;> simp [upSign, Sign.Uses, Layout.Sign.Uses, not_block hk, no_block hk, num_uses hk, keygen_iff hk]
omit hk in
theorem cmp_len (c r) : (upCmp c).len r = c.len r := by cases c <;> rfl
theorem blind_uses (β) : (upBlind β).Uses k ↔ β.Uses (kindDown k) := by
  cases β <;> simp [upBlind, Blind.Uses, Layout.Blind.Uses, not_block hk, no_block hk, num_uses hk, cmp_uses hk, keygen_iff hk, cmp_len]
theorem twin_uses (τ) : (upTwin τ).Uses k ↔ τ.Uses (kindDown k) := by
  cases τ <;> simp [upTwin, Factors.Uses, Layout.Factors.Uses, not_block hk, no_block hk, keygen_iff hk]
theorem mask_uses (m) : (upMask m).Uses k ↔ m.Uses (kindDown k) := by
  cases m <;> simp [upMask, Mask.Uses, Layout.Mask.Uses, not_block hk, no_block hk, row_uses hk, blind_uses hk, twin_uses hk,
    keygen_iff hk, down_c hk, ← up_size]
theorem name_uses (x) : (upName x).Uses k ↔ x.Uses (kindDown k) := by
  cases x <;> simp [upName, Name.Uses, Layout.Name.Uses, sign_uses hk, mask_uses hk, keygen_iff hk, reshare_iff hk]
theorem place_up (r : Layout.RowId) (i : Fin r.size) :
    k.place (i.cast (up_size r)) = ((kindDown k).place i).cast (up_size r) := Fin.ext (by simp [Kind.place, Layout.Kind.place, down_c hk])
theorem pr_uses (p) : (upPr p).Uses k ↔ p.Uses (kindDown k) := by
  have m := mask_uses hk; have n := name_uses hk
  cases p
  case row r l i => exact and_congr (by simp only [upPr, Pr.sides, place_up hk]; exact m (.key r _ l)) (m (.mask r i))
  case sign s => exact and_congr (n (.sign s)) (n (.sign s))
  case blind β => exact and_congr (m (.blind β)) (m (.blind β))
  case twin τ => exact and_congr (m (.left τ)) (m (.right τ))
  case sg b g => exact and_congr (n (.sign (.sg b g))) (m (.sg b g))
  case cross i x => exact iff_of_false (fun h => not_block hk h.1) fun h => no_block hk _ h.1
  case sq i => exact and_congr (n (.source i)) (n (.source i))
  case tw i => exact and_congr (m (.tw i)) (n (.source i))
theorem sides_up {p : Layout.Pr} (h : p.Uses (kindDown k)) :
    (upPr p).sides k = (upName (p.sides (kindDown k)).1, upName (p.sides (kindDown k)).2) := by
  cases p
  case row r l i => simp only [upPr, Pr.sides, place_up hk]; rfl
  case cross i x => exact (no_block hk _ h.1).elim
  all_goals rfl

/-! ## Each name of the session is an image -/
theorem row_onto {r : RowId} (h : r.Uses k) : ∃ r', upRow r' = r := by
  cases r
  case tag => exact ⟨.tag, rfl⟩
  case key b => exact ⟨.key b, rfl⟩
  case tie g => exact ⟨.tie g, rfl⟩
  case omega g => exact ⟨.omega g, rfl⟩
  case bits => exact ⟨.bits, rfl⟩
  case tz x => exact ⟨.tz x, rfl⟩
  all_goals exact (not_block hk h).elim
theorem cand_onto {c : Cand} (h : c.Uses k) : ∃ c', upCand c' = c := by
  cases c
  case key c => exact ⟨.key c, rfl⟩
  exact (not_block hk h).elim
theorem num_onto {n : NumId} (h : n.Uses k) : ∃ n', upNum n' = n := by
  cases n
  case cand c => obtain ⟨c, rfl⟩ := cand_onto hk h; exact ⟨.cand c, rfl⟩
  exact (not_block hk h).elim
theorem sign_onto {s : Sign} (h : s.Uses k) : ∃ s', upSign s' = s := by
  cases s
  case qm i j => exact ⟨.qm i j, rfl⟩
  case bit n i a => obtain ⟨n, rfl⟩ := num_onto hk h; exact ⟨.bit n (i.cast (up_g n).symm) a, rfl⟩
  all_goals exact (not_block hk h).elim
theorem mask_onto {m : Mask} (h : m.Uses k) : ∃ m', upMask m' = m := by
  have twin {τ : Factors} (h : τ.Uses k) : ∃ τ', upTwin τ' = τ := by
    cases τ
    case gm b i => exact ⟨.gm b i, rfl⟩
    exact (not_block hk h).elim
  cases m
  case key r u l => obtain ⟨r, rfl⟩ := row_onto hk h.1; exact ⟨.key r (u.cast (up_size r).symm) l, rfl⟩
  case mask r i => obtain ⟨r, rfl⟩ := row_onto hk h; exact ⟨.mask r (i.cast (up_size r).symm), rfl⟩
  case left τ => obtain ⟨τ, rfl⟩ := twin h; exact ⟨.left τ, rfl⟩
  case right τ => obtain ⟨τ, rfl⟩ := twin h; exact ⟨.right τ, rfl⟩
  case tw i => exact ⟨.tw i, rfl⟩
  case blind β =>
    cases β
    case pair n i => obtain ⟨n, rfl⟩ := num_onto hk h; exact ⟨.blind (.pair n (i.cast (up_g n).symm)), rfl⟩
    case gram i => exact ⟨.blind (.gram i), rfl⟩
    case join => exact (not_block hk h.1).elim
    case round c r j s =>
      cases c
      case th => exact (not_block hk h.1).elim
      case good c => obtain ⟨c, rfl⟩ := cand_onto hk h.1; exact ⟨.blind (.round (.good c) r j s), rfl⟩
      case cap x y => exact ⟨.blind (.round (.cap x y) r j s), rfl⟩
  all_goals exact (not_block hk h).elim
theorem name_onto {x : Name} (h : x.Uses k) : ∃ x', upName x' = x := by
  cases x
  case sign s => obtain ⟨s, rfl⟩ := sign_onto hk h; exact ⟨.sign s, rfl⟩
  case mask m => obtain ⟨m, rfl⟩ := mask_onto hk h; exact ⟨.mask m, rfl⟩
  case plain p => exact ⟨.plain p, rfl⟩
  case source i => exact ⟨.source i, rfl⟩
end Refine.MoulinBlock.Shorter
