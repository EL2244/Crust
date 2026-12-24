# keeps shapes, bytes, verdicts and noise margins
/^prep K/d
/^least time/d
s/ core-s encode .*, code / code /
s/ | S [^|]* ms |/ |/
s/ | us a word.*//
s/ prep core-s .*), hint/ hint/
s/ | client ms [^|]*| server ms [^|]*|/ |/
s/; client ms .*; z /; z /
s/| commit [^|]*, kept /| kept /
s/| prep core-s [0-9.]*, /| /
