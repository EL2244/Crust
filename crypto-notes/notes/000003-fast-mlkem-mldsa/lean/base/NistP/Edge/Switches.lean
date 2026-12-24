/-! # Switches of the C parser -/
namespace NistP.Edge.C

/-- `narrow:x` admits parameters named `x` of fewer than 64 bits in exported functions, `narrow:calls` such integers in the prototypes of
external functions. -/
def switches (s : String) : List String := s.splitOn " "

end NistP.Edge.C
